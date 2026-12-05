"""s02_honda_law: the Honda law G_2 itself, computed from its logarithm.

The bivariate law F(X,Y) = e(l(X) + l(Y)), l = sum_k t^(q^k)/p^k, is computed in exact
rational arithmetic up to a total degree d.  Checks:
  * (I1): every coefficient of F of total degree <= d lies in Z_(p) (d = 60 for p = 2, 3).
  * (I5): v = 1/l' lies in 1 + pZ[[t]] (to degree 400 for p = 2, 3, 5, 7).
  * Remark 6.1 input: e(z) = z - z^4/2 + z^7 + ... for p = 2 (so 7![z^7]e = 7!).
  * Lemma 2.1, checked against the group law (not against the paper's derivation):
    with Delta_j g := [u^j] g(F(t,u)), for g = t^k, 1 <= k <= q, and all t-degrees covered
    by the truncation,
        Delta_j t^k = D^j t^k / j!            (0 <= j < q),
        Delta_q t^k = D^q t^k / q! + D t^k / p,
    where D = v d/dt with v = 1/l'.
  * Remark 2.6 (the identity behind the R-only proof of Lemmas 2.1 and 2.1'):
    P(F(t,u)) * dF/du (t,u) = P(u), with P = l' = 1/v, to total degree d - 1, for the Honda
    law (p = 2, 3; d = 40) and Katz's G(alpha) for (p, alpha) = (2, 3), (3, 2) (d = 30).
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
import math
from p2lib import Report, honda_log, honda_logderiv, s_inv, s_revert, apply_D, vp

rep = Report("s02_honda_law")


def bmul(a, b, d, umax=None):
    c = {}
    for (i1, j1), x in a.items():
        for (i2, j2), y in b.items():
            i, j = i1 + i2, j1 + j2
            if i + j > d or (umax is not None and j > umax):
                continue
            c[(i, j)] = c.get((i, j), 0) + x * y
    return {k: v for k, v in c.items() if v != 0}


for p, d in ((2, 60), (3, 60)):
    q = p * p
    l = honda_log(p, d)
    e = s_revert(l, d)
    G = {}
    for i, c in enumerate(l):
        if c:
            G[(i, 0)] = G.get((i, 0), 0) + c
            G[(0, i)] = G.get((0, i), 0) + c
    F = {}
    Gk = dict(G)
    for k in range(1, d + 1):
        if e[k]:
            for key, val in Gk.items():
                F[key] = F.get(key, 0) + e[k] * val
        if k < d:
            Gk = bmul(Gk, G, d)
    F = {k: v for k, v in F.items() if v != 0}
    nonint = [k for k, v in F.items() if vp(v, p) < 0]
    rep.check("(I1) Honda law p=%d integral to total degree %d" % (p, d), not nonint,
              "%d nonzero coefficients, non-integral: %s" % (len(F), nonint[:3]))
    sym = all(F.get((j, i), 0) == v for (i, j), v in F.items())
    rep.check("(I1) Honda law p=%d symmetric, F(X,0) = X" % p,
              sym and F.get((1, 0)) == 1 and all(not (j == 0 and i != 1) for (i, j) in F))
    if p == 2:
        rep.check("e(z) = z - z^4/2 + z^7 + ... (p = 2)", e[1] == 1 and e[4] == Fr(-1, 2) and e[7] == 1
                  and all(e[i] == 0 for i in (2, 3, 5, 6)), "e_4 = %s, e_7 = %s" % (e[4], e[7]))

    # Lemma 2.1 against the group law
    v = s_inv(honda_logderiv(p, d), d)
    Fu = {k: val for k, val in F.items() if k[1] <= q}
    bad = []
    Fk = {(0, 0): 1}
    for k in range(1, q + 1):
        Fk = bmul(Fk, Fu, d, umax=q)
        # D^j t^k exactly
        Dj = [[0] * (d + 1)]
        g = [0] * (d + 1)
        g[k] = 1
        Dj = [g]
        for jj in range(q):
            Dj.append(apply_D(Dj[-1], v, d))
        for jj in range(q + 1):
            pred = [Fr(x, math.factorial(jj)) for x in Dj[jj]]
            if jj == q:
                pred = [pred[i] + Fr(Dj[1][i], p) for i in range(d + 1)]
            for i in range(0, d - jj + 1):
                if Fk.get((i, jj), 0) != pred[i]:
                    bad.append((k, jj, i))
    rep.check("Lemma 2.1 from the group law, p=%d: Delta_j t^k (k <= q, j <= q), t-degree <= %d - j"
              % (p, d), not bad, "mismatches %s" % bad[:5])

for p in (2, 3, 5, 7):
    N = 400
    v = s_inv(honda_logderiv(p, N), N)
    ok = v[0] == 1 and all(x % p == 0 for x in v[1:])
    rep.check("(I5) v = 1/l' in 1 + pZ[[t]] for Honda, p=%d, degree <= %d" % (p, N), ok)

# Remark 2.6 identity P(F) * dF/du = P(u)
from p2lib import bivariate_law, bmul as bmul2
def galpha_log(p, alpha, N):
    q = p * p
    L = [Fr(0)] * (N + 1)
    L[1] = Fr(1)
    for mdeg in range(2, N + 1):
        s, i = Fr(0), 1
        while mdeg - i * (q - 1) >= 1:
            k = mdeg - i * (q - 1)
            if L[k] and k >= i:
                s += L[k] * math.comb(k, i) * p ** (k - i) * alpha ** i
            i += 1
        L[mdeg] = s / (p - p ** mdeg)
    return L
for tag, p, l, d in (("Honda p=2", 2, honda_log(2, 40), 40), ("Honda p=3", 3, honda_log(3, 40), 40),
                     ("G(3) p=2", 2, galpha_log(2, 3, 30), 30), ("G(2) p=3", 3, galpha_log(3, 2, 30), 30)):
    F = bivariate_law(l, d)
    P = [i * l[i] for i in range(1, d + 1)]          # P = l'
    PF = {(0, 0): P[0]}
    Fi = {(0, 0): 1}
    for i in range(1, d):
        Fi = bmul2(Fi, F, d)
        if P[i]:
            for key, val in Fi.items():
                PF[key] = PF.get(key, 0) + P[i] * val
    dF = {(i, j - 1): j * c for (i, j), c in F.items() if j >= 1}
    lhs = bmul2(PF, dF, d - 1)
    rhs = {(0, j): P[j] for j in range(d) if P[j]}
    ok = all(lhs.get(k, 0) == rhs.get(k, 0) for k in set(lhs) | set(rhs) if k[0] + k[1] <= d - 1)
    rep.check("Remark 2.6 identity P(F(t,u)) dF/du = P(u), %s, total degree <= %d" % (tag, d - 1), ok)

rep.finish()
