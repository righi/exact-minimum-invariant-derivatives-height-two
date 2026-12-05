"""s01_arithmetic: the elementary arithmetic used in the proofs.

Checks (all primes p < 60 unless stated, n <= 3000):
  * Lemma 2.2: w = (p^2)!/p^(p+1) is an integer = 1 mod p; the two displayed values 3, 4480.
  * Base case of Lemma 2.3: for 1 <= n <= q-1, A(n) = floor(n/p) = v_p(n!).
  * Claim 2.4 (i): p + A(n-q+1) = A(n) for n >= q.
  * Claim 2.4 (ii): p + 1 + A(n-q) >= A(n), with equality iff n >= q+1 and n mod (q-1) in T.
  * Key Lemma, Step 2: A(m-1) = A(m) for m = n - q at every tie with r(n) = 1, and with
    r(n) = ip for odd p; Step 3 (p = 2, r = 2): A(3s-1) = 2s - 1 (s >= 1), A(3s+1) = 2s.
  * Remark 2.5: E_2(n) = c_2 n - delta(n) with delta(n) > 0 (exact rational identity),
    hence E_2(n) <= A(n) and a_2(n) = max(E_2(n), A(n), 0) = A(n) for n >= 1.
  * Corollary 1: A(n) = floor(np/(q-1)) iff (q-1) does not divide n; otherwise
    A(n) = np/(q-1) - 1.
  * Factorial inequality behind [BK, Prop. 3.3] at e = 1, h = 2:
    v_p(k!) >= kp/(q-1) - 1, with equality iff k = q-1 (checked for k <= 3000);
    consequently v_p(k!) >= A(k) for all k >= 1 (used in Remark 2.7).
  * Remark 6.3-6.5 constant: c(r) = r!/p^floor(r/p) is prime to p for 1 <= r < q.
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
import math
from p2lib import Report, A, katz, r_of, T_set, is_tie, w_const, vp_int, primes_upto, c_of, vp_fact

rep = Report("s01_arithmetic")
PR = primes_upto(59)
NMAX = 3000

# Lemma 2.2
bad = [p for p in PR if math.factorial(p * p) % p ** (p + 1) or w_const(p) % p != 1 % p]
rep.check("Lemma 2.2: (p^2)!/p^(p+1) integral and = 1 mod p, all p < 60", not bad, "failures %s" % bad)
rep.check("Lemma 2.2 displayed values 4!/2^3 = 3 and 9!/3^4 = 4480",
          w_const(2) == 3 and w_const(3) == 4480, "got %d, %d" % (w_const(2), w_const(3)))

# base case
bad = []
for p in PR:
    q = p * p
    for n in range(1, q):
        if not (A(n, p) == n // p == vp_fact(n, p)):
            bad.append((p, n))
rep.check("Lemma 2.3 base: A(n) = floor(n/p) = v_p(n!) for 1 <= n < q, all p < 60", not bad, str(bad[:5]))

# c(r) prime to p
bad = [(p, r) for p in PR for r in range(1, p * p) if c_of(r, p) % p == 0]
rep.check("c(r) = r!/p^floor(r/p) prime to p for 1 <= r < q, all p < 60", not bad, str(bad[:5]))

# Claim 2.4
bad_i, bad_ii, bad_tie = [], [], []
for p in PR:
    q = p * p
    T = T_set(p)
    for n in range(q, NMAX + 1):
        if p + A(n - q + 1, p) != A(n, p):
            bad_i.append((p, n))
        lhs = p + 1 + A(n - q, p)
        if lhs < A(n, p):
            bad_ii.append((p, n))
        tie_pred = (n >= q + 1) and (n % (q - 1) in T)
        if (lhs == A(n, p)) != tie_pred or tie_pred != is_tie(n, p):
            bad_tie.append((p, n))
rep.check("Claim 2.4(i): p + A(n-q+1) = A(n), q <= n <= 3000, all p < 60", not bad_i, str(bad_i[:5]))
rep.check("Claim 2.4(ii): p + 1 + A(n-q) >= A(n), q <= n <= 3000, all p < 60", not bad_ii, str(bad_ii[:5]))
rep.check("Claim 2.4(ii): equality iff n >= q+1 and n mod (q-1) in T", not bad_tie, str(bad_tie[:5]))

# Key Lemma step 2 / step 3
bad2, bad3 = [], []
for p in PR:
    q = p * p
    for n in range(q + 1, NMAX + 1):
        if not is_tie(n, p):
            continue
        r = r_of(n, p)
        m = n - q
        if r == 1 or (p % 2 == 1):
            if A(m - 1, p) != A(m, p):
                bad2.append((p, n))
        else:  # p = 2, r = 2
            s = (m - 1) // 3
            if not (m % 3 == 1 and A(m, p) == 2 * s and (s == 0 or A(3 * s - 1, p) == 2 * s - 1)):
                bad3.append((p, n))
rep.check("Key Lemma Step 2: A(m-1) = A(m) at ties (r = 1, or p odd), n <= 3000", not bad2, str(bad2[:5]))
rep.check("Key Lemma Step 3 (p = 2, r = 2): A(m) = 2s, A(3s-1) = 2s-1", not bad3, str(bad3[:5]))

# Remark 2.5
bad = []
for p in PR[:8]:
    q = p * p
    c2 = Fr(p, q - 1)
    for n in range(1, NMAX + 1):
        E2 = 0
        k = p
        while k <= n:
            E2 += n // k
            k *= q
        x, delta = n, Fr(0)
        while x:
            d = x % q
            d0, d1 = d % p, d // p
            delta += Fr(p * d0 + d1, q - 1)
            x //= q
        if not (Fr(E2) == c2 * n - delta and delta > 0 and E2 <= A(n, p)
                and max(E2, A(n, p), 0) == A(n, p)):
            bad.append((p, n))
rep.check("Remark 2.5: E_2 = c_2 n - delta, delta > 0, E_2 <= A, a_2 = A (p <= 19, n <= 3000)", not bad, str(bad[:5]))

# Corollary 1
bad = []
for p in PR:
    q = p * p
    for n in range(1, NMAX + 1):
        if n % (q - 1):
            ok = A(n, p) == katz(n, p)
        else:
            ok = A(n, p) == n * p // (q - 1) - 1 == katz(n, p) - 1
        if not ok:
            bad.append((p, n))
rep.check("Corollary 1 arithmetic: A(n) = Katz exponent iff (q-1) does not divide n, else one less",
          not bad, str(bad[:5]))

# BK Prop 3.3 at e = 1, h = 2
bad, eq = [], []
for p in PR[:10]:
    q = p * p
    for k in range(1, NMAX + 1):
        lhs = (q - 1) * vp_fact(k, p)     # compare (q-1) v_p(k!) with kp - (q-1)
        rhs = k * p - (q - 1)
        if lhs < rhs:
            bad.append((p, k))
        if lhs == rhs:
            eq.append((p, k))
        if vp_fact(k, p) < A(k, p):
            bad.append(("A", p, k))
eq_ok = all(k == p * p - 1 for (p, k) in eq) and len(eq) == len(PR[:10])
rep.check("v_p(k!) >= kp/(q-1) - 1 and v_p(k!) >= A(k), k <= 3000, p <= 29", not bad, str(bad[:5]))
rep.check("equality v_p(k!) = kp/(q-1) - 1 exactly at k = q-1", eq_ok, "equalities %s" % eq)

rep.finish()
