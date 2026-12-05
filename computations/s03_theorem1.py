"""s03_theorem1: Theorem 1 (Honda group G_2), Corollary 1, Remarks 2.7, 4.1, 4.2.

X(n,k) = (D^n t^k)(0) is computed by direct iteration of D = v d/dt, v = 1/l' (see p2lib),
modulo p^M with M = max(A(N) + 25, N/(p-1) + 10).  A residue 0 mod p^M means
ord >= M, which exceeds every lower bound tested; the valuations that must be exact
(ord X(n, r(n)) and the minimum) are asserted to be < M - 2.
Since (D^n f)(0) = sum_k f_k X(n,k) and p^m R is an ideal, the minimum over integral f of
ord_p (D^n f)(0) equals min_k ord_p X(n,k) (k = 0 contributes only at n = 0).

Checks, for p = 2, 3, 5, 7, 11, 13 with n <= 300 and p = 2, 3 with n <= 600:
  (a)  ord_p X(n, r(n)) = A(n)  and  min_{1<=k<=n} ord_p X(n,k) = A(n);
  (b)  U(n) := X(n, r(n))/p^A(n) = (-1)^j(n) r(n)!/p^floor(r(n)/p)  (mod p);
       U(n+q-1) = -U(n) (mod p);
  Remark 4.1: X(n,k) = 0 unless k = n (mod q-1);
  Remark 2.7 ([BK] bound for the Honda group): ord_p X(n,k) >= v_p(k!) + (n-k)p/(q-1)
       for every k <= n, with equality at k = r(n);
  Corollary 1: the minimum equals floor(np/(q-1)) iff (q-1) does not divide n, else one less;
       at n = q-1, 2(q-1), ... the function p t^(q-1) has ord exactly floor(np/(q-1)).
Single facts:
  Remark 4.1: p = 3, n = 11: k = 11 and k = 3 both give ord 4 = A(11).
  Remark 4.2: p = 2, U(n) mod 4 for n = 1..15 is 1,1,3,1,1,1,3,3,1,3,3,3,1,1,3.
  Mutation test: replacing (-1)^j by 1 makes (b) fail at exactly 28 orders (p = 3, n <= 60).
  Precision test: p = 2, n <= 300 recomputed with M + 40: identical valuations and U mod p^2.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from p2lib import (Report, A, katz, r_of, j_of, c_of, vp_res, vp_fact, honda_logderiv,
                   s_inv, rows)

rep = Report("s03_theorem1")


def table(p, N, extra=25, Mforce=None):
    # M exceeds every lower bound used: A(n) + 25, and n/(p-1) >= v_p(k!) + (n-k)p/(q-1)
    M = max(A(N, p) + extra, N // (p - 1) + 10)
    if Mforce:
        M = Mforce
    m = p ** M
    v = s_inv(honda_logderiv(p, N), N, m)
    return M, rows(v, N, m)


def run(p, N):
    q = p * p
    M, X = table(p, N)
    fa, fmin, fu, fstep, f41, fbk, fbkeq, fcor, prec = [], [], [], [], [], [], [], [], []
    U = {}
    for n in range(1, N + 1):
        r, j, a = r_of(n, p), j_of(n, p), A(n, p)
        row = X[n]
        vals = [vp_res(row[k], p, M) for k in range(n + 1)]
        if vals[r] >= M - 2 or min(vals[1:]) >= M - 2:
            prec.append(n)
        if vals[r] != a:
            fa.append(n)
        if min(vals[1:]) != a:
            fmin.append(n)
        u = (row[r] // p ** a) if vals[r] >= a else None
        U[n] = u
        target = ((-1) ** j * c_of(r, p)) % p
        if u is None or (u - target) % p:
            fu.append(n)
        for k in range(1, n + 1):
            if (k - n) % (q - 1) and row[k] % (p ** M):
                f41.append((n, k))
            if row[k] % (p ** M):
                # (q-1) * ord >= (q-1) v_p(k!) + (n-k) p
                if (q - 1) * vals[k] < (q - 1) * vp_fact(k, p) + (n - k) * p:
                    fbk.append((n, k))
        if (q - 1) * vals[r] != (q - 1) * vp_fact(r, p) + (n - r) * p:
            fbkeq.append(n)
        # Corollary 1
        mn = min(vals[1:])
        if n % (q - 1):
            ok = mn == katz(n, p)
        else:
            ok = mn == katz(n, p) - 1 and vp_res(p * row[q - 1], p, M) == katz(n, p)
        if not ok:
            fcor.append(n)
    for n in range(1, N - q + 2):
        if U[n] is None or U[n + q - 1] is None or (U[n + q - 1] + U[n]) % p:
            fstep.append(n)
    tag = "p=%d, n<=%d" % (p, N)
    rep.check("precision: M > n/(p-1) + 9 and ord X(n,r(n)) < M-2, %s" % tag, not prec, str(prec[:5]))
    rep.check("Thm 1(a): ord X(n,r(n)) = A(n), %s" % tag, not fa, str(fa[:5]))
    rep.check("Thm 1(a): min_k ord X(n,k) = A(n), %s" % tag, not fmin, str(fmin[:5]))
    rep.check("Thm 1(b): U(n) = (-1)^j r!/p^[r/p] mod p, %s" % tag, not fu, str(fu[:5]))
    rep.check("Thm 1(b): U(n+q-1) = -U(n) mod p, %s" % tag, not fstep, str(fstep[:5]))
    rep.check("Remark 4.1: X(n,k) = 0 unless k = n mod (q-1), %s" % tag, not f41, str(f41[:5]))
    rep.check("Remark 2.7 [BK]: ord X(n,k) >= v_p(k!) + (n-k)p/(q-1), %s" % tag, not fbk, str(fbk[:5]))
    rep.check("Remark 2.7 [BK]: equality at k = r(n), %s" % tag, not fbkeq, str(fbkeq[:5]))
    rep.check("Corollary 1 (minimum vs Katz's exponent; p t^(q-1) at multiples), %s" % tag,
              not fcor, str(fcor[:5]))
    return M, X, U


for p, N in ((2, 600), (3, 600), (5, 300), (7, 300), (11, 300), (13, 300)):
    M, X, U = run(p, N)
    if p == 3:
        ok = (vp_res(X[11][11], 3, M) == 4 and vp_res(X[11][3], 3, M) == 4 and A(11, 3) == 4)
        rep.check("Remark 4.1: p=3, n=11: ord X(11,11) = ord X(11,3) = 4 = A(11)", ok)
        mut = sum(1 for n in range(1, 61) if (U[n] - c_of(r_of(n, 3), 3)) % 3)
        rep.check("mutation test: (-1)^j -> 1 fails at 28 orders (p=3, n<=60)", mut == 28, "fails at %d" % mut)
    if p == 2:
        seq = [U[n] % 4 for n in range(1, 16)]
        rep.check("Remark 4.2: U(n) mod 4, p=2, n=1..15", seq == [1, 1, 3, 1, 1, 1, 3, 3, 1, 3, 3, 3, 1, 1, 3],
                  ",".join(map(str, seq)))
        M2, X2 = table(2, 300, Mforce=M + 40)
        same = all(vp_res(X[n][k], 2, M) == vp_res(X2[n][k], 2, M2) for n in range(1, 301)
                   for k in range(1, n + 1) if X2[n][k] % 2 ** M2) and \
            all((X[n][r_of(n, 2)] >> A(n, 2)) % 4 == (X2[n][r_of(n, 2)] >> A(n, 2)) % 4 for n in range(1, 301))
        rep.check("precision test: p=2, n<=300 recomputed modulo 2^(M+40), M = %d: identical" % M, same)

rep.finish()
