"""s04_keylemma: Key Lemma 3.1, the recursion (**), and Remark 3.2 (Honda group).

Delta_q t^r is computed in exact integer arithmetic as
    Delta_q t^r = (D^q t^r + (q-1)! p D t^r) / q!          (Lemma 2.1, cleared of denominators)
and the division by q! is checked to be exact (an integrality check).  Lemma 2.1 itself is
checked against the bivariate group law in s02.  Then
    Y(n) = (D^(n-q) Delta_q t^r)(0) = sum_i X(n-q, i) [t^i] Delta_q t^r,   r = r(n),
with X from direct iteration of D (p2lib.rows).

Checks:
  * (**): X(n) = -w p^p X(n-q+1) + w p^(p+1) Y(n) for all q <= n <= N   (consistency of the
    two independent computations of X and Delta_q);
  * Lemma 2.3 consequence: ord Y(n) >= A(n-q) for all n >= q;
  * Key Lemma: ord Y(n) >= A(n-q) + 1 at every tie order n <= N;
  * tie counts and "sharp" counts (ord Y(n) = A(n-q)+1 exactly):
      p = 2, N = 300: 197 ties, 98 sharp;  p = 3, N = 200: 71 ties, 24 sharp;
      p = 5, N = 200: 36 ties, 21 sharp;   p = 7, N = 160: reported only.
  * Remark 3.2 (mod p supports): for r in T, Delta_q t^r mod p is supported on exponents
    divisible by p (to degree N - q); p = 2: Delta_4 t = t^6 + t^12 (mod 2, degree <= 40),
    Delta_4 t^2 = t^4 (mod 2, degree <= 40), Delta_4 t^3 mod 2 contains t^5;
    p = 3: Delta_9 t^r supported on multiples of 3 exactly for r in {1, 3, 6} (r <= 8).
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import math
from p2lib import (Report, A, r_of, is_tie, T_set, w_const, vp_res, honda_logderiv, s_inv,
                   rows, apply_D)

rep = Report("s04_keylemma")
EXPECT = {(2, 300): (197, 98), (3, 200): (71, 24), (5, 200): (36, 21), (7, 160): None}

for (p, N), expect in EXPECT.items():
    q = p * p
    w = w_const(p)
    M = A(N, p) + 30
    m = p ** M
    vex = s_inv(honda_logderiv(p, N), N)          # exact integers
    v = [x % m for x in vex]
    X = rows(v, N, m)
    Tdeg = N - q
    dq = {}
    nondiv = []
    for r in range(1, q):
        # each application of D loses one degree of a truncated series: work to degree N
        g = [0] * (N + 1)
        g[r] = 1
        Dg = [g]
        for _ in range(q):
            Dg.append(apply_D(Dg[-1], vex, N))
        num = [Dg[q][i] + math.factorial(q - 1) * p * Dg[1][i] for i in range(Tdeg + 1)]
        if any(x % math.factorial(q) for x in num):
            nondiv.append(r)
        dq[r] = [x // math.factorial(q) for x in num]
    rep.check("q! divides D^q t^r + (q-1)! p D t^r exactly (r < q), p=%d, degree <= %d" % (p, Tdeg),
              not nondiv, str(nondiv))
    bad_rec, bad_lb, bad_kl = [], [], []
    ties = sharp = 0
    for n in range(q, N + 1):
        r = r_of(n, p)
        Y = sum(X[n - q][i] * dq[r][i] for i in range(n - q + 1)) % m
        lhs = X[n][r] % m
        rhs = (-w * p ** p * X[n - q + 1][r] + w * p ** (p + 1) * Y) % m
        if lhs != rhs:
            bad_rec.append(n)
        vy = vp_res(Y, p, M)
        if vy < A(n - q, p):
            bad_lb.append(n)
        if is_tie(n, p):
            ties += 1
            if vy < A(n - q, p) + 1:
                bad_kl.append(n)
            if vy == A(n - q, p) + 1:
                sharp += 1
            if vy >= M - 2:
                bad_kl.append(("precision", n))
    tag = "p=%d, n<=%d" % (p, N)
    rep.check("(**) X(n) = -w p^p X(n-q+1) + w p^(p+1) Y(n), %s" % tag, not bad_rec, str(bad_rec[:5]))
    rep.check("ord Y(n) >= A(n-q) for all n >= q, %s" % tag, not bad_lb, str(bad_lb[:5]))
    rep.check("Key Lemma: ord Y(n) >= A(n-q)+1 at all %d ties, %s" % (ties, tag), not bad_kl, str(bad_kl[:5]))
    if expect:
        rep.check("tie/sharp counts %s = %s" % (tag, expect), (ties, sharp) == expect, "got %d ties, %d sharp" % (ties, sharp))
    else:
        rep.info("%s: %d ties, %d sharp (ord Y = A(n-q)+1)" % (tag, ties, sharp))
    # Remark 3.2
    T = T_set(p)
    supp = {r: [i for i in range(Tdeg + 1) if dq[r][i] % p] for r in range(1, q)}
    okT = all(all(i % p == 0 for i in supp[r]) for r in T)
    rep.check("Remark 3.2: Delta_q t^r mod p supported on multiples of p for r in T, %s" % tag, okT)
    if p == 2:
        s1 = [i for i in supp[1] if i <= 40]
        s2 = [i for i in supp[2] if i <= 40]
        rep.check("Remark 3.2: Delta_4 t = t^6 + t^12 mod 2 (degree <= 40)", s1 == [6, 12], str(s1))
        rep.check("Remark 3.2: Delta_4 t^2 = t^4 mod 2 (degree <= 40)", s2 == [4], str(s2))
        rep.check("Remark 3.2: Delta_4 t^3 mod 2 contains t^5", 5 in supp[3], str(supp[3][:6]))
        rep.info("Delta_4 t mod 2 support up to degree %d: %s" % (Tdeg, supp[1]))
    if p == 3:
        good = sorted(r for r in range(1, q) if all(i % 3 == 0 for i in supp[r]))
        rep.check("Remark 3.2: p=3, Delta_9 t^r supported on multiples of 3 exactly for r in {1,3,6}",
                  good == [1, 3, 6], str(good))

rep.finish()
