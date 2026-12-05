"""s05_lagrange: Lemma 7.1 (Lagrange form) and Remark 4.3 (leading-term witnesses), Honda.

Lemma 7.1: for k = n (mod q-1), j = (n-k)/(q-1),
    p^j X(n,k) = (n-1)! k [y^j] Phi(y)^(-n),   Phi(y) = sum_m p^(N_m - m) y^(N_m),
    N_m = (q^m - 1)/(q-1).
Checked against direct iteration of D for p = 2 (n <= 300), 3 (n <= 200), 5 (n <= 150).
Also Phi = 1 + y (mod p^(q-1)).

Remark 4.3.  Write [y^j]Phi^(-n) = binom(-n, j) + E.  Since Phi = (1+y)(1 + z) with
z in p^(q-1) y^(q+1) Z_(p)[[y]], and v_p binom(n+i-1, i) >= v_p(n) - v_p(i), one has
E = 0 for j <= q and v_p(E) >= q - 1 + v_p(n) in general.  Call k a "leading-term witness"
at n if the binomial term decides the valuation (j <= q, or v_p binom(-n,j) < q-1+v_p(n))
and the resulting valuation  -j + v_p((n-1)!) + v_p(k) + v_p(binom(-n,j))  equals A(n).
Claim (p = 2, n <= 300): no leading-term witness exists at exactly 93 orders, the first n = 46.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import math
from p2lib import Report, A, vp_int, vp_fact, honda_logderiv, s_inv, s_pow, rows

rep = Report("s05_lagrange")

for p, N in ((2, 300), (3, 200), (5, 150)):
    q = p * p
    M = A(N, p) + N // (q - 1) + 30
    m = p ** M
    X = rows(s_inv(honda_logderiv(p, N), N, m), N, m)
    J = N // (q - 1)
    Phi = [0] * (J + 1)
    mm = 0
    while (q ** mm - 1) // (q - 1) <= J:
        Nm = (q ** mm - 1) // (q - 1)
        Phi[Nm] = p ** (Nm - mm)
        mm += 1
    ok_phi = Phi[0] == 1 and Phi[1] == 1 and all(x % p ** (q - 1) == 0 for x in Phi[2:])
    rep.check("Phi = 1 + y mod p^(q-1), p=%d" % p, ok_phi)
    inv = s_inv(Phi, J)
    bad = []
    for n in range(1, N + 1):
        pw = s_pow(inv, n, J, m)
        for k in range(1, n + 1):
            if (n - k) % (q - 1):
                continue
            jj = (n - k) // (q - 1)
            lhs = (p ** jj * X[n][k]) % m
            rhs = (math.factorial(n - 1) * k * pw[jj]) % m
            if lhs != rhs:
                bad.append((n, k))
    rep.check("Lemma 7.1 agrees with direct D-iteration, p=%d, n<=%d (mod p^%d)" % (p, N, M), not bad, str(bad[:5]))

p, q, N = 2, 4, 300
fails = []
for n in range(1, N + 1):
    found = False
    for k in range(n % (q - 1) or (q - 1), n + 1, q - 1):
        jj = (n - k) // (q - 1)
        b = (-1) ** jj * math.comb(n + jj - 1, jj)
        vb = vp_int(b, p)
        decided = jj <= q or vb < q - 1 + vp_int(n, p)
        if decided and -jj + vp_fact(n - 1, p) + vp_int(k, p) + vb == A(n, p):
            found = True
            break
    if not found:
        fails.append(n)
rep.check("Remark 4.3: no leading-term witness at 93 orders n <= 300 (p=2), first n = 46",
          len(fails) == 93 and fails[0] == 46, "count %d, first %s" % (len(fails), fails[:3]))
rep.finish()
