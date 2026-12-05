"""s08_remark61: Remark 6.1 (the naive witness t^r(n) is not coordinate-independent).

H is the law with l_H = l o phi, l the Honda logarithm, phi(s) = s + ... integral.  By
Step G, (D_H^n s^k)(0) = (D^n (phi^-1(t))^k)(0) = sum_i X(n,i) [t^i] (phi^-1)^k, where X is
the Honda table.  Exact integer arithmetic for the three examples:
  p = 2, phi = s + s^7,  n = 7:  (D_H^7 s)(0) = X(7,1) - X(7,7) = 7! - 7! = 0, A(7) = 4;
                                 (D_H^7 s^7)(0) = 7!, v_2(7!) = 4;  [s^6] l_H' = 7;
  p = 3, phi = s + s^17, n = 17: (D_H^17 s)(0) = 0, A(17) = 6;
  p = 5, phi = s + s^49, n = 49: ord (D_H^49 s)(0) > A(49) = 10.
Random dense coordinates (sampling scheme, stated for reproducibility): for p in {2, 3, 5}
and i = 0..4, phi_i(s) = s + sum_{m=2}^{200} c_m s^m with
c_m = hash_int("rem61:p:i:m", -1000, 1000) (SHA-256 based, see p2lib).  For n <= 200 we count
the orders with ord (D_H^n s^r(n))(0) > A(n) (the minimum A(n) itself is coordinate-
independent by Step G).  The counts are reported, and we check that every failure has
r(n) = 1.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import math
from fractions import Fraction as Fr
from p2lib import (Report, A, r_of, vp_int, vp_res, hash_int, honda_logderiv, honda_log, s_inv, s_revert,
                   s_pow, s_mul, s_deriv, s_compose_sparse, rows, value_on)

rep = Report("s08_remark61")

# exact examples
for p, e, n in ((2, 7, 7), (3, 17, 17), (5, 49, 49)):
    q = p * p
    X = rows(s_inv(honda_logderiv(p, n), n), n)        # exact integers
    phi = [0] * (n + 1)
    phi[1] = 1
    phi[e] = 1
    inv = s_revert(phi, n)
    val = value_on(X[n], inv)
    tag = "p=%d phi=s+s^%d n=%d" % (p, e, n)
    if p == 5:
        rep.check("Remark 6.1 %s: ord (D_H^n s)(0) > A(n) = %d" % (tag, A(n, p)),
                  val == 0 or vp_int(val, p) > A(n, p), "value %s, ord %s" % (val, vp_int(val, p)))
    else:
        rep.check("Remark 6.1 %s: (D_H^n s)(0) = 0, A(n) = %d" % (tag, A(n, p)), val == 0 and A(n, p) == {2: 4, 3: 6}[p])
    if p == 2:
        rep.check("p=2: X(7,1) = X(7,7) = 7! and (D_H^7 s^7)(0) = 7!, v_2(7!) = 4",
                  X[7][1] == X[7][7] == math.factorial(7) and value_on(X[7], s_pow(inv, 7, 7)) == 5040
                  and vp_int(5040, 2) == 4)
        lH = s_compose_sparse({i: c for i, c in enumerate(honda_log(2, 8)) if c}, phi[:9], 8)
        dlH = s_deriv(lH)
        rep.check("p=2: coefficient of s^6 in l_H' is 7 (so (L2) fails for H)", dlH[6] == 7, str(dlH[6]))

# random dense coordinates
N = 200
total_fail_r = set()
EXPECTED = {2: [33, 0, 0, 33, 0], 3: [0, 8, 0, 8, 8], 5: [2, 0, 1, 2, 1]}   # as stated in Remark 6.1
for p in (2, 3, 5):
    q = p * p
    M = A(N, p) + 25
    m = p ** M
    X = rows(s_inv(honda_logderiv(p, N), N, m), N, m)
    counts = []
    minbad = 0
    for i in range(5):
        phi = [0, 1] + [hash_int("rem61:%d:%d:%d" % (p, i, mm), -1000, 1000) for mm in range(2, N + 1)]
        inv = s_revert([x % m for x in phi], N, m)
        pw = {r: s_pow(inv, r, N, m) for r in range(1, q)}
        fails = []
        for n in range(1, N + 1):
            r = r_of(n, p)
            if vp_res(value_on(X[n], pw[r], m), p, M) != A(n, p):
                fails.append(n)
                total_fail_r.add(r)
        counts.append(fails)
    rep.check("random coordinates p=%d: failure counts per coordinate = %s" % (p, EXPECTED[p]),
              [len(f) for f in counts] == EXPECTED[p], str([len(f) for f in counts]))
    if p == 2:
        rep.check("p=2: each nonempty failure set is exactly {n <= 200 : n = 1 mod 6, n >= 7}",
                  all(f == [] or f == list(range(7, 201, 6)) for f in counts))
    for i, f in enumerate(counts):
        res = sorted(set(n % (2 * (q - 1)) for n in f))
        rep.info("p=%d coordinate %d: t^r(n) fails at %d orders n <= %d; n mod 2(q-1) in %s; first %s"
                 % (p, i, len(f), N, res, f[:6]))
rep.check("random coordinates: every naive failure has r(n) = 1", total_fail_r <= {1}, str(sorted(total_fail_r)))
rep.finish()
