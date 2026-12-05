"""p2lib: shared exact-arithmetic toolkit for the P2 computations package.

Pure Python 3 (standard library only).  Every number is exact: Python integers,
fractions.Fraction, or residues modulo p^M where M is chosen so that every valuation
that matters is < M (the scripts assert this).  Working modulo p^M is exact for the
quantities computed here because they lie in Z_(p) (or in a free Z_(p)-module), and an
element x of Z_(p) satisfies ord_p(x) = v < M iff its residue mod p^M has valuation v.

Conventions
-----------
* p is a prime, q = p^2.
* A(n) = ceil(np/(q-1)) - 1 for n >= 1, A(0) = 0.
* r(n) in [1, q-1] with r(n) = n mod (q-1);  j(n) = (n - r(n))/(q-1).
* c(r) = r!/p^floor(r/p)   (a positive integer prime to p for 1 <= r < q).
* T = {1, p, 2p, ..., (p-1)p}  (the tie residues).
* A power series is a Python list a[0..N] (coefficient of t^i at index i).
* X(n,k) = (D^n t^k)(0) where D = v(t) d/dt.  rows(v, N, m) returns the table
  X[n][k], 0 <= k <= n <= N, computed by the recursion
      X(n+1, j) = j * sum_{i >= j-1} X(n, i) * v_{i-j+1},
  which is (D^{n+1} t^j)(0) = (D^n (j t^{j-1} v))(0).  This is direct iteration of D;
  it uses no identity from the paper.
"""
import hashlib
import math
import operator
import sys
import time
from fractions import Fraction as Fr

INF = float("inf")


# ----------------------------------------------------------------------------------
# reporting
# ----------------------------------------------------------------------------------
class Report:
    """Collects PASS/FAIL lines.  finish() prints a summary and exits non-zero on FAIL."""

    def __init__(self, name):
        self.name = name
        self.npass = 0
        self.nfail = 0
        self.t0 = time.time()
        print("=" * 78)
        print("%s   (Python %s)" % (name, sys.version.split()[0]))
        print("=" * 78)
        sys.stdout.flush()

    def check(self, label, ok, detail=""):
        if ok:
            self.npass += 1
        else:
            self.nfail += 1
        print("%s  %s%s" % ("PASS" if ok else "FAIL", label, ("  [" + detail + "]") if detail else ""))
        sys.stdout.flush()
        return ok

    def info(self, text):
        print("      " + text)
        sys.stdout.flush()

    def finish(self):
        dt = time.time() - self.t0
        print("-" * 78)
        print("SUMMARY %s: %d PASS, %d FAIL, %.1f s" % (self.name, self.npass, self.nfail, dt))
        sys.stdout.flush()
        sys.exit(1 if self.nfail else 0)


# ----------------------------------------------------------------------------------
# arithmetic
# ----------------------------------------------------------------------------------
def vp_int(x, p):
    """p-adic valuation of an integer (INF for 0)."""
    if x == 0:
        return INF
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def vp(x, p):
    """p-adic valuation of an integer or Fraction (INF for 0)."""
    x = Fr(x)
    if x == 0:
        return INF
    return vp_int(x.numerator, p) - vp_int(x.denominator, p)


def vp_res(x, p, M):
    """Valuation of a residue modulo p^M; returns M if x == 0 mod p^M (precision exhausted)."""
    x %= p ** M
    if x == 0:
        return M
    return vp_int(x, p)


def vp_fact(n, p):
    """v_p(n!) by Legendre's formula."""
    v, k = 0, p
    while k <= n:
        v += n // k
        k *= p
    return v


def to_res(x, mod):
    """Fraction (or int) with denominator prime to the modulus -> residue."""
    x = Fr(x)
    return (x.numerator * pow(x.denominator, -1, mod)) % mod


def A(n, p):
    if n == 0:
        return 0
    q = p * p
    return -((-n * p) // (q - 1)) - 1


def katz(n, p):
    return (n * p) // (p * p - 1)


def r_of(n, p):
    q = p * p
    return (n - 1) % (q - 1) + 1


def j_of(n, p):
    return (n - r_of(n, p)) // (p * p - 1)


def c_of(r, p):
    return math.factorial(r) // p ** (r // p)


def T_set(p):
    return {1} | {i * p for i in range(1, p)}


def is_tie(n, p):
    q = p * p
    return n >= q + 1 and (n % (q - 1)) in T_set(p)


def w_const(p):
    return math.factorial(p * p) // p ** (p + 1)


def primes_upto(n):
    return [k for k in range(2, n + 1) if all(k % d for d in range(2, int(k ** 0.5) + 1))]


# ----------------------------------------------------------------------------------
# deterministic pseudo-random integers (independent of Python's random module)
# ----------------------------------------------------------------------------------
def hash_int(tag, lo, hi):
    """Deterministic integer in [lo, hi] derived from SHA-256 of the string tag."""
    h = int.from_bytes(hashlib.sha256(tag.encode()).digest(), "big")
    return lo + h % (hi - lo + 1)


# ----------------------------------------------------------------------------------
# power series; m = modulus (int) or None (exact arithmetic on ints/Fractions)
# ----------------------------------------------------------------------------------
def _red(x, m):
    return x % m if m else x


def s_mul(a, b, N, m=None):
    c = [0] * (N + 1)
    for i, ai in enumerate(a[: N + 1]):
        if ai == 0:
            continue
        lim = min(len(b), N + 1 - i)
        for jj in range(lim):
            bj = b[jj]
            if bj:
                c[i + jj] += ai * bj
    if m:
        c = [x % m for x in c]
    return c


def s_inv(a, N, m=None):
    """1/a for a[0] invertible (mod m, or exactly)."""
    if m:
        b0 = pow(a[0] % m, -1, m)
    else:
        b0 = Fr(1, 1) / a[0] if not isinstance(a[0], int) or a[0] not in (1, -1) else a[0]
    b = [0] * (N + 1)
    b[0] = b0
    for n in range(1, N + 1):
        s = 0
        for i in range(1, min(n, len(a) - 1) + 1):
            if a[i]:
                s += a[i] * b[n - i]
        b[n] = _red(-s * b0, m)
    return b


def s_pow(a, k, N, m=None):
    res = [1] + [0] * N
    base = list(a[: N + 1]) + [0] * max(0, N + 1 - len(a))
    while k:
        if k & 1:
            res = s_mul(res, base, N, m)
        k >>= 1
        if k:
            base = s_mul(base, base, N, m)
    return res


def s_deriv(a):
    return [i * a[i] for i in range(1, len(a))] + [0]


def s_compose(f, g, N, m=None):
    """f(g) with g[0] = 0 (Horner)."""
    res = [0] * (N + 1)
    for i in range(min(len(f) - 1, N), -1, -1):
        res = s_mul(res, g, N, m)
        res[0] = _red(res[0] + f[i], m)
    return res


def s_compose_sparse(fd, g, N, m=None):
    """f(g) for f given as {exponent: coefficient}, g[0] = 0."""
    res = [0] * (N + 1)
    for e, cf in fd.items():
        if e > N or cf == 0:
            continue
        ge = s_pow(g, e, N, m)
        for i in range(N + 1):
            res[i] += cf * ge[i]
    return [_red(x, m) for x in res]


def s_revert(phi, N, m=None):
    """Compositional inverse of phi = t + phi_2 t^2 + ... (exactly or mod m).

    Solves phi(psi(t)) = t degree by degree, keeping the table P[k][n] = [t^n] psi^k.
    Cost O(N^3/6) ring operations; no division is needed.
    """
    assert phi[0] == 0 and phi[1] == 1
    psi = [0] * (N + 1)
    psi[1] = 1
    P = [[0] * (N + 1) for _ in range(N + 1)]
    P[1][1] = 1
    for k in range(2, N + 1):
        P[k][k] = 1
    for n in range(2, N + 1):
        # [t^n] psi^k for k >= 2 depends only on psi_1..psi_{n-1}
        for k in range(2, n):
            s = 0
            Pk1 = P[k - 1]
            for i in range(1, n - k + 2):
                if psi[i]:
                    s += psi[i] * Pk1[n - i]
            P[k][n] = _red(s, m)
        s = 0
        for k in range(2, min(n, len(phi) - 1) + 1):
            if phi[k]:
                s += phi[k] * P[k][n]
        psi[n] = _red(-s, m)
        P[1][n] = psi[n]
    return psi


def apply_D(g, v, N, m=None):
    """D g = v * g' (truncated at degree N)."""
    return s_mul(v, s_deriv(g), N, m)


# ----------------------------------------------------------------------------------
# the table X(n,k) = (D^n t^k)(0)
# ----------------------------------------------------------------------------------
def rows(v, N, m=None):
    X = [[1]]
    vv = list(v[: N + 1]) + [0] * max(0, N + 1 - len(v))
    mul = operator.mul
    for n in range(N):
        prev = X[-1]
        new = [0] * (n + 2)
        for jx in range(1, n + 2):
            s = sum(map(mul, prev[jx - 1 : n + 1], vv[0 : n - jx + 2]))
            new[jx] = (jx * s) % m if m else jx * s
        X.append(new)
    return X


def value_on(Xrow, g, m=None):
    """(D^n g)(0) = sum_k g_k X(n,k) for a series g, given the row X(n, .)."""
    s = sum(map(operator.mul, Xrow, g[: len(Xrow)]))
    return s % m if m else s


# ----------------------------------------------------------------------------------
# logarithms
# ----------------------------------------------------------------------------------
def honda_logderiv(p, N):
    """l'(t) for the Honda law G_2: sum_k p^k t^(q^k - 1)  (integer series)."""
    q = p * p
    d = [0] * (N + 1)
    k = 0
    while q ** k - 1 <= N:
        d[q ** k - 1] = p ** k
        k += 1
    return d


def honda_log(p, N):
    q = p * p
    l = [Fr(0)] * (N + 1)
    k = 0
    while q ** k <= N:
        l[q ** k] = Fr(1, p ** k)
        k += 1
    return l


def hazewinkel_lambdas(p, vs, kmax, mul=None, add=None, zero=Fr(0), one=Fr(1), powf=None, scal=None):
    """Hazewinkel recursion p*lambda_k = sum_{i<k} lambda_i v_{k-i}^{p^i} over Q (default)
    or over a ring given by callables.  vs[1], vs[2], ... are the generators (missing = 0)."""
    if mul is None:
        lam = [Fr(1)]
        for k in range(1, kmax + 1):
            s = Fr(0)
            for i in range(k):
                vk = vs[k - i] if k - i < len(vs) else 0
                s += lam[i] * Fr(vk) ** (p ** i)
            lam.append(s / p)
        return lam
    lam = [one]
    for k in range(1, kmax + 1):
        s = zero
        for i in range(k):
            vk = vs[k - i] if k - i < len(vs) else None
            if vk is None:
                continue
            s = add(s, mul(lam[i], powf(vk, p ** i)))
        lam.append(scal(s, Fr(1, p)))
    return lam


# ----------------------------------------------------------------------------------
# bivariate laws and p-series from a logarithm (exact rationals)
# ----------------------------------------------------------------------------------
def bmul(a, b, d, umax=None):
    """Product of bivariate polynomials {(i,j): c}, truncated at total degree d (and j <= umax)."""
    c = {}
    for (i1, j1), x in a.items():
        for (i2, j2), y in b.items():
            i, j = i1 + i2, j1 + j2
            if i + j > d or (umax is not None and j > umax):
                continue
            c[(i, j)] = c.get((i, j), 0) + x * y
    return {k: v for k, v in c.items() if v != 0}


def bivariate_law(l, d):
    """F(X,Y) = e(l(X) + l(Y)) up to total degree d, l = t + ... a list of Fractions."""
    e = s_revert(list(l[: d + 1]) + [0] * max(0, d + 1 - len(l)), d)
    G = {}
    for i, c in enumerate(l[: d + 1]):
        if c:
            G[(i, 0)] = G.get((i, 0), 0) + c
            G[(0, i)] = G.get((0, i), 0) + c
    F, Gk = {}, dict(G)
    for k in range(1, d + 1):
        if e[k]:
            for key, val in Gk.items():
                F[key] = F.get(key, 0) + e[k] * val
        if k < d:
            Gk = bmul(Gk, G, d)
    return {k: v for k, v in F.items() if v != 0}


def p_series(l, p, deg):
    """[p]_F = e(p l) up to degree deg (exact)."""
    ll = list(l[: deg + 1]) + [0] * max(0, deg + 1 - len(l))
    e = s_revert(ll, deg)
    return s_compose(e, [p * x for x in ll], deg)


def log_from_endo(f, p, N):
    """Logarithm l with l(f(X)) = p l(X), f = pX + ... (integer list): the Lubin-Tate /
    functional-equation logarithm, l_m (p - p^m) = [X^m] sum_{k<m} l_k f^k."""
    l = [Fr(0)] * (N + 1)
    l[1] = Fr(1)
    fk = [[1] + [0] * N]
    for k in range(1, N + 1):
        fk.append(s_mul(fk[-1], f, N))
    for mdeg in range(2, N + 1):
        s = sum(l[k] * fk[k][mdeg] for k in range(1, mdeg))
        l[mdeg] = s / (p - p ** mdeg)
    return l


def v_from_log(l, N, mod):
    """v = 1/l' modulo mod; asserts that l' is p-integral (denominators prime to mod)."""
    d = [Fr(i) * l[i] for i in range(1, N + 2)] if len(l) > N + 1 else \
        [Fr(i) * l[i] for i in range(1, len(l))] + [Fr(0)] * (N + 2 - len(l))
    dres = [to_res(x, mod) for x in d[: N + 1]]
    return s_inv(dres, N, mod)
