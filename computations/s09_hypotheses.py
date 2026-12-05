"""s09_hypotheses: Proposition 6.5, Remarks 6.4, 6.6 and 6.7 (the role of the hypotheses).

Rings R = Z_(p)[x]/(m(x)), m monic, with Z_(p)-basis 1, x, ..., x^(d-1); for such R,
y in p^k R iff every coordinate of y lies in p^k Z_(p), so ord_p is the minimum of the
coordinate valuations.  Laws: Hazewinkel p-typical laws over R with generators (v1, v2, v3),
l = sum lambda_k t^(p^k), p lambda_k = sum_{i<k} lambda_i v_{k-i}^(p^i); integral by
universality.  With v1 = 0 we have lambda_1 = 0, so theta = psi = t: the witness of
Theorem 3 / Proposition 6.5 is t^r(n).  a_q is computed from [p] = e(p l).

Cases (n <= 60 unless stated):
 (a) R = Z_p x Z_p (m = x^2 - x), factors: Honda and the height-3 law (v2, v3) = (p, 1);
     a_q = (1, p) up to units, not a unit mod p, not nilpotent:  min = A(n) for all n, and
     ord (D^n t^r)(0) = A(n)  (Proposition 6.5(2); p = 2, 3).
 (b) nilpotent a_q mod p (v1 = 0, v2 = a, v3 = 1): first n with min != A(n) is
     n = 8 for R = Z_2[sqrt2], a = sqrt2;  n = 18 for R = Z_3[sqrt3], a = sqrt3;
     n = 8 for R = Z_2[y]/(y^2), a = y.
 (c) height 3 over Z_p (v2 = p, v3 = 1): min at n = q is >= A(q)+1 = p+1 (Prop 6.5(3)).
 In (a)-(c): the congruence U(n) = (-a_q)^j(n) c(r(n)) (mod pR) of Remark 6.4 holds, where
     X(n, r(n)) = p^A(n) U(n)  (in particular X(n, r(n)) in p^A(n) R).
 (d) Remark 6.7: R = Z_p[sqrt p], v1 = sqrt p, v2 = 1 (p = 2, 3; n <= 50):
     pi-orders of a_1..a_q are 2,1,4,0 (p=2) and 2,inf,1,inf,6,inf,5,inf,0 (p=3);
     (D^p t)(0) = -(p-1)! sqrt p;  min_k ord_p X(n,k) - A(n) <= 0 for 2 <= n <= 50, and equals
     -9 (p=2), -6 (p=3) at n = 50; min pi-order at n = 50 is 49 vs 2A(50) = 66 (p=2) and
     24 vs 36 (p=3).
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from p2lib import Report, A, r_of, j_of, c_of, vp, vp_int, to_res, INF

rep = Report("s09_hypotheses")


class Ring:
    def __init__(self, p, m):
        self.p, self.m, self.d = p, m, len(m) - 1      # m = [m0, ..., m_{d-1}, 1]

    def zero(self):
        return (0,) * self.d

    def one(self):
        return (1,) + (0,) * (self.d - 1)

    def const(self, c):
        return (c,) + (0,) * (self.d - 1)

    def add(self, a, b):
        return tuple(x + y for x, y in zip(a, b))

    def scal(self, a, c):
        return tuple(x * c for x in a)

    def mul(self, a, b, mod=None):
        d = self.d
        c = [0] * (2 * d - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    if y:
                        c[i + j] += x * y
        for k in range(2 * d - 2, d - 1, -1):
            if c[k]:
                ck = c[k]
                c[k] = 0
                for i in range(d):
                    c[k - d + i] -= ck * self.m[i]
        c = c[:d]
        if mod:
            c = [x % mod for x in c]
        return tuple(c)

    def pow(self, a, e):
        r = self.one()
        for _ in range(e):
            r = self.mul(r, a)
        return r

    def ordp(self, a, M):
        return min(min(vp_int(x % self.p ** M, self.p), M) if x % self.p ** M else M for x in a)

    def res(self, a, mod):
        return tuple(to_res(x, mod) for x in a)


def series_inv(R, a, N, mod):
    assert a[0] == R.one()
    b = [R.zero()] * (N + 1)
    b[0] = R.one()
    for n in range(1, N + 1):
        s = R.zero()
        for i in range(1, n + 1):
            if any(a[i]):
                s = R.add(s, R.mul(a[i], b[n - i]))
        b[n] = tuple((-x) % mod for x in s)
    return b


def rows_R(R, v, N, mod):
    X = [[R.one()]]
    for n in range(N):
        prev = X[-1]
        new = [R.zero()] * (n + 2)
        for j in range(1, n + 2):
            s = R.zero()
            for i in range(j - 1, n + 1):
                if any(prev[i]) and any(v[i - j + 1]):
                    s = R.add(s, R.mul(prev[i], v[i - j + 1]))
            new[j] = tuple((j * x) % mod for x in s)
        X.append(new)
    return X


def build(R, vs, N, M):
    """lambda_k over R (x) Q, then v = 1/l' modulo p^M, and [p] = e(p l) to degree q (exact)."""
    p = R.p
    q = p * p
    kmax = 0
    while p ** (kmax + 1) <= max(N + 1, q):
        kmax += 1
    one = tuple(Fr(x) for x in R.one())
    lam = [one]
    for k in range(1, kmax + 1):
        s = tuple(Fr(0) for _ in range(R.d))
        for i in range(k):
            if k - i < len(vs) and vs[k - i] is not None:
                s = R.add(s, R.mul(lam[i], R.pow(vs[k - i], p ** i)))
        lam.append(R.scal(s, Fr(1, p)))
    mod = p ** M
    dl = [R.zero()] * (N + 1)
    for k in range(kmax + 1):
        if p ** k - 1 <= N:
            cf = R.scal(lam[k], p ** k)
            assert all(vp(x, p) >= 0 for x in cf), "l' not integral"
            dl[p ** k - 1] = R.res(cf, mod)
    v = series_inv(R, dl, N, mod)
    # exact [p] to degree q: l(t) and e by reversion over R (x) Q
    L = [tuple(Fr(0) for _ in range(R.d)) for _ in range(q + 1)]
    for k in range(kmax + 1):
        if p ** k <= q:
            L[p ** k] = lam[k]
    e = [tuple(Fr(0) for _ in range(R.d)) for _ in range(q + 1)]
    e[1] = one
    # solve l(e(z)) = z degree by degree
    for n in range(2, q + 1):
        # coefficient of z^n in sum_{k>=2} L_k e^k with e known below n
        acc = tuple(Fr(0) for _ in range(R.d))
        for k in range(2, n + 1):
            if any(L[k]):
                ek = power_coeff(R, e, k, n)
                acc = R.add(acc, R.mul(L[k], ek))
        e[n] = R.scal(acc, -1)
    pl = [R.scal(x, p) for x in L]
    ps = [tuple(Fr(0) for _ in range(R.d)) for _ in range(q + 1)]
    for k in range(1, q + 1):
        if any(e[k]):
            for n in range(k, q + 1):
                ps[n] = R.add(ps[n], R.mul(e[k], power_coeff(R, pl, k, n)))
    return v, ps


def power_coeff(R, a, k, n):
    """[t^n] a(t)^k for a series a with a[0] = 0 (exact, small degrees)."""
    cur = [R.one()] + [R.zero()] * n
    cur = [tuple(Fr(x) for x in c) for c in cur]
    for _ in range(k):
        new = [tuple(Fr(0) for _ in range(R.d)) for _ in range(n + 1)]
        for i in range(n + 1):
            if any(cur[i]):
                for j in range(1, n + 1 - i):
                    if j < len(a) and any(a[j]):
                        new[i + j] = R.add(new[i + j], R.mul(cur[i], a[j]))
        cur = new
    return cur[n]


def analyse(R, vs, N, label, check_witness=None, expect_first=None, cong=True, n_q_bound=False):
    p = R.p
    q = p * p
    M = A(N, p) + 30
    mod = p ** M
    v, ps = build(R, vs, N, M)
    X = rows_R(R, v, N, mod)
    aq = ps[q]
    h2 = all(all(vp(x, p) >= 1 for x in ps[i]) for i in range(1, q))
    rep.check("%s: (H2) holds" % label, h2)
    aq_modp = tuple(to_res(x, p) for x in aq)
    rep.info("%s: a_q mod p = %s (coordinates in basis 1, x)" % (label, aq_modp))
    first, fwit, fcong = None, [], []
    for n in range(1, N + 1):
        r, j, a = r_of(n, p), j_of(n, p), A(n, p)
        mn = min(R.ordp(X[n][k], M) for k in range(1, n + 1))
        if mn != a and first is None:
            first = n
        if check_witness and R.ordp(X[n][r], M) != a:
            fwit.append(n)
        if cong:
            if R.ordp(X[n][r], M) < a:
                fcong.append(n)
            else:
                U = tuple((x // p ** a) for x in X[n][r])
                target = R.scal(R.pow(R.res(R.scal(aq, -1), p ** 3), j), c_of(r, p))
                if any((u - t) % p for u, t in zip(U, target)):
                    fcong.append(n)
    if check_witness:
        rep.check("%s: min = A(n) and witness t^r(n) for all n <= %d" % (label, N),
                  first is None and not fwit, "first min failure %s, witness failures %s" % (first, fwit[:4]))
    if expect_first is not None:
        rep.check("%s: first n with min != A(n) is %d" % (label, expect_first), first == expect_first, "got %s" % first)
    if cong:
        rep.check("%s: Remark 6.4 congruence U(n) = (-a_q)^j c(r) mod pR, n <= %d" % (label, N), not fcong, str(fcong[:5]))
    if n_q_bound:
        mq = min(R.ordp(X[q][k], M) for k in range(1, q + 1))
        rep.check("%s: Prop 6.5(3): min at n = q is >= A(q)+1 = %d" % (label, p + 1), mq >= p + 1, "min %d" % mq)
    return X, ps, M


N = 60
for p in (2, 3):
    R = Ring(p, [0, -1, 1])          # x^2 = x;  c0 + c1 x  <->  (c0 + c1, c0)
    v2 = (p, 1 - p)                   # (1, p)
    v3 = (1, -1)                      # (0, 1)
    analyse(R, [None, R.zero(), v2, v3], N, "(a) Z_%d x Z_%d, a_q ~ (1,%d)" % (p, p, p), check_witness=True)
analyse(Ring(2, [-2, 0, 1]), [None, (0, 0), (0, 1), (1, 0)], N, "(b) Z_2[sqrt2], v2 = sqrt2", expect_first=8)
analyse(Ring(3, [-3, 0, 1]), [None, (0, 0), (0, 1), (1, 0)], N, "(b) Z_3[sqrt3], v2 = sqrt3", expect_first=18)
analyse(Ring(2, [0, 0, 1]), [None, (0, 0), (0, 1), (1, 0)], N, "(b') Z_2[y]/(y^2), v2 = y", expect_first=8)
for p in (2, 3):
    analyse(Ring(p, [0, 1]), [None, (0,), (p,), (1,)], N, "(c) Z_%d, height 3 (v2=%d, v3=1)" % (p, p), n_q_bound=True)

# (d) Remark 6.7
EXP = {2: ([2, 1, 4, 0], -9, (49, 66)), 3: ([2, INF, 1, INF, 6, INF, 5, INF, 0], -6, (24, 36))}
for p in (2, 3):
    q = p * p
    R = Ring(p, [-p, 0, 1])
    Nd = 50
    M = 80
    v, ps = build(R, [None, (0, 1), (1, 0)], Nd, M)
    X = rows_R(R, v, Nd, p ** M)

    def piord_exact(a):
        o0 = 2 * vp(a[0], p) if a[0] else INF
        o1 = 2 * vp(a[1], p) + 1 if a[1] else INF
        return min(o0, o1)

    def piord(a):
        o0 = 2 * vp_int(a[0] % p ** M, p) if a[0] % p ** M else INF
        o1 = 2 * vp_int(a[1] % p ** M, p) + 1 if a[1] % p ** M else INF
        return min(o0, o1)

    pio = [piord_exact(ps[i]) for i in range(1, q + 1)]
    rep.check("(d) Remark 6.7 p=%d: pi-orders of a_1..a_q = %s" % (p, EXP[p][0]), pio == EXP[p][0], str(pio))
    import math
    target = (0, (-math.factorial(p - 1)) % p ** M)
    rep.check("(d) p=%d: (D^p t)(0) = -(p-1)! sqrt p" % p, tuple(x % p ** M for x in X[p][1]) == target)
    gaps = [min(R.ordp(X[n][k], M) for k in range(1, n + 1)) - A(n, p) for n in range(1, Nd + 1)]
    rep.check("(d) p=%d: min ord_p - A(n) <= 0 for 2 <= n <= 50, = %d at n = 50" % (p, EXP[p][1]),
              all(g <= 0 for g in gaps[1:]) and gaps[-1] == EXP[p][1], "gap(50) = %d, max gap(n>=2) = %d" % (gaps[-1], max(gaps[1:])))
    mpi = min(piord(X[Nd][k]) for k in range(1, Nd + 1))
    rep.check("(d) p=%d: min pi-order at n = 50 is %d vs 2A(50) = %d" % ((p,) + EXP[p][2]),
              (mpi, 2 * A(Nd, p)) == EXP[p][2], "got (%s, %d)" % (mpi, 2 * A(Nd, p)))

rep.finish()
