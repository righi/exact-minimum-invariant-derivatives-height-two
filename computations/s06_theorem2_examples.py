"""s06_theorem2_examples: Katz's groups G(alpha) (Theorem 2) and Lubin-Tate laws outside (L2).

G(alpha): the law with [p](X) = pX + alpha X^q.  Its logarithm L is determined by
L(pX + alpha X^q) = p L(X):
    L_m (p - p^m) = sum_{i>=1} L_{m-i(q-1)} binom(m-i(q-1), i) p^(m-i(q-1)-i) alpha^i.
Checks for (p, alpha) in {(2,1),(2,3),(3,1),(3,2),(5,2),(5,3)}:
  * the law e(L(X)+L(Y)) is p-integral to total degree d (d = 40, 40, 60 for p = 2, 3, 5);
  * e(pL) = pX + alpha X^q to degree 60 (consistency of L);
  * (L2): m L_m in pZ_(p) for 2 <= m <= 81; L_m = 0 for 2 <= m < q, so z = t;
  * for n <= 80: min_k ord X(n,k) = A(n), ord X(n, r(n)) = A(n), and
    U(n) = (-alpha)^j(n) r(n)!/p^floor(r(n)/p) (mod p)  (Theorem 2);
  * mutation: with +alpha instead of -alpha the unit law fails (p = 3, 5; reported count).
Lubin-Tate laws (logarithm from l(f(X)) = p l(X)), n <= 60:
  f = 3X + 3X^2 + X^9 (p = 3; (L2) fails), 3X + 3X^3 + 3X^5 + X^9 (p = 3), 2X + 2X^3 + X^4 (p = 2):
  min_k ord X(n,k) = A(n).
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
import math
from p2lib import (Report, A, r_of, j_of, c_of, vp, vp_res, rows, bivariate_law, p_series,
                   log_from_endo, v_from_log)

rep = Report("s06_theorem2_examples")
DEG = {2: 40, 3: 40, 5: 60}


def galpha_log(p, alpha, N):
    q = p * p
    L = [Fr(0)] * (N + 1)
    L[1] = Fr(1)
    for m in range(2, N + 1):
        s = Fr(0)
        i = 1
        while m - i * (q - 1) >= 1:
            k = m - i * (q - 1)
            if L[k] and k >= i:
                s += L[k] * math.comb(k, i) * p ** (k - i) * alpha ** i
            i += 1
        L[m] = s / (p - p ** m)
    return L


def check_law(tag, l, p, N, unit=None, wit_r=True):
    q = p * p
    M = A(N, p) + 25
    m = p ** M
    v = v_from_log(l, N, m)
    X = rows(v, N, m)
    fmin, fwit, fu, fmut = [], [], [], []
    for n in range(1, N + 1):
        r, j, a = r_of(n, p), j_of(n, p), A(n, p)
        vals = [vp_res(X[n][k], p, M) for k in range(1, n + 1)]
        if min(vals) != a or a >= M - 2:
            fmin.append(n)
        if wit_r and vals[r - 1] != a:
            fwit.append(n)
        if unit is not None and vals[r - 1] == a:
            u = X[n][r] // p ** a
            if (u - (-unit) ** j * c_of(r, p)) % p:
                fu.append(n)
            if (u - unit ** j * c_of(r, p)) % p:
                fmut.append(n)
    rep.check("%s: min_k ord X(n,k) = A(n), n <= %d" % (tag, N), not fmin, str(fmin[:5]))
    if wit_r:
        rep.check("%s: witness t^r(n) (z = t), n <= %d" % (tag, N), not fwit, str(fwit[:5]))
    if unit is not None:
        rep.check("%s: U(n) = (-alpha)^j r!/p^[r/p] mod p, n <= %d" % (tag, N), not fu, str(fu[:5]))
    return fmut


for p, alpha in ((2, 1), (2, 3), (3, 1), (3, 2), (5, 2), (5, 3)):
    q = p * p
    N = 80
    L = galpha_log(p, alpha, N + 2)
    tag = "G(alpha) p=%d alpha=%d" % (p, alpha)
    d = DEG[p]
    F = bivariate_law(L, d)
    nonint = [k for k, x in F.items() if vp(x, p) < 0]
    rep.check("%s: law p-integral to total degree %d" % (tag, d), not nonint, str(nonint[:3]))
    ps = p_series(L, p, 60)
    target = [0] * 61
    target[1], target[q] = p, alpha
    rep.check("%s: e(pL) = pX + alpha X^q to degree 60" % tag, ps == target)
    l2 = all(vp(mdeg * L[mdeg], p) >= 1 for mdeg in range(2, N + 2) if L[mdeg]) and \
        all(L[mdeg] == 0 for mdeg in range(2, q))
    rep.check("%s: (L2) m L_m in pZ_(p) (m <= %d) and L_m = 0 for 2 <= m < q" % (tag, N + 1), l2)
    fmut = check_law(tag, L, p, N, unit=alpha)
    if p > 2:
        rep.info("%s: mutation -alpha -> +alpha fails at %d orders n <= %d" % (tag, len(fmut), N))
        rep.check("%s: mutation +alpha is detected" % tag, len(fmut) > 0)

for p, f in ((3, [0, 3, 3, 0, 0, 0, 0, 0, 0, 1]), (3, [0, 3, 0, 3, 0, 3, 0, 0, 0, 1]), (2, [0, 2, 0, 2, 1])):
    N = 60
    l = log_from_endo(f, p, N + 2)
    l2 = all(vp(mdeg * l[mdeg], p) >= 1 for mdeg in range(2, N + 2) if l[mdeg])
    tag = "LT p=%d f=%s" % (p, "+".join("%dX^%d" % (c, i) for i, c in enumerate(f) if c))
    rep.info("%s: (L2) %s" % (tag, "holds to degree %d" % (N + 1) if l2 else "fails"))
    if f == [0, 3, 3, 0, 0, 0, 0, 0, 0, 1]:
        rep.check("%s: (L2) fails" % tag, not l2)
    check_law(tag, l, p, N, wit_r=False)

rep.finish()
