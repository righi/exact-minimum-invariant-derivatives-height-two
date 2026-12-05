"""s07_theorem3: Theorem 3, Remark 6.3, and the naive witness, on non-p-typical laws.

Laws.  G = Hazewinkel p-typical law with generators (v1, v2, ...):
    l_G = sum_k lambda_k t^(p^k),  p lambda_k = sum_{i<k} lambda_i v_{k-i}^(p^i).
G is integral (universality of Hazewinkel's generators).  For an integral coordinate change
phi(s) = s + ..., F is the law with l_F = l_G o phi (so phi: F -> G is a strict
isomorphism and F is integral).  F is not p-typical in general.
Generators used (v1 in pZ, v2 a unit, so (H2) and a_q a unit mod p hold):
    L1 = (0, 1)  [Honda],  L2 = (p, 1, 1),  L3 = (3p, -1, p+2, 7),  L4 = (p^2, 1+p, 5, -3).
Coordinates: phi = s;  s + s^2;  s + s^(2q-1);  s + s^2 + 3s^3 + s^5 - s^7;  and a dense
phi = s + sum_{m=2}^{N} c_m s^m with c_m = hash_int("dense:p:law:m", -10, 10) (SHA-256).
Ranges: p = 2 (n <= 100), p = 3 (n <= 90), p = 5 (n <= 80), p = 7 (n <= 100).

For each of the 4 x 5 laws per prime:
  * (H2) for [p]_F and a_q(F) a unit mod p (exact, from [p]_F = phi^-1 o [p]_G o phi);
  * Theorem 3(1): p^k l_{p^k} in p^ceil(k/2) Z_(p) (p^k <= N), in particular l_p in Z_(p);
  * Lemma 6.2: theta, defined by l_G'(theta) = l_F with l_G' = sum_k l_{F,p^k} t^(p^k), is
    integral (to degree N, at working precision);
  * Theorem 3(2): min_k ord X_F(n,k) = A(n) and ord (D^n psi^r(n))(0) = A(n),
    psi = theta + l_p theta^p;
  * Theorem 3(3): U(n) = (-a_q)^j(n) r!/p^floor(r/p) (mod p);
  * Remark 6.3 (observation): ord (D^n theta^r(n))(0) = A(n) (reported; not a theorem);
  * naive witness t^r(n): number of orders where ord (D^n t^r(n))(0) > A(n) (reported).
Controls: height 1 (v1 = 1) and height 3 (v1 = p, v2 = p, v3 = 1) give min != A(n) at
many orders; the mutation -a_q -> +a_q is detected.

Arithmetic: everything is done modulo p^K, K = M + S, where M = A(N) + 25 and p^S clears the
denominators of all lambda_k and l_{F,n} (n <= N); see the comments in run_law.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from p2lib import (Report, A, r_of, j_of, c_of, vp, vp_res, to_res, hash_int, s_mul, s_pow, s_inv,
                   s_revert, s_compose, rows, value_on, hazewinkel_lambdas, p_series, INF)

rep = Report("s07_theorem3")


def coords(p, N, law):
    q = p * p
    out = []
    out.append(("id", [0, 1]))
    out.append(("s+s^2", [0, 1, 1]))
    c = [0] * (2 * q); c[1] = 1; c[2 * q - 1] = 1
    out.append(("s+s^(2q-1)", c))
    out.append(("s+s^2+3s^3+s^5-s^7", [0, 1, 1, 3, 0, 1, 0, -1]))
    d = [0, 1] + [hash_int("dense:%d:%s:%d" % (p, law, mm), -10, 10) for mm in range(2, N + 1)]
    out.append(("dense", d))
    return out


def run_law(p, vs, phi, N, want_theorem=True):
    q = p * p
    kmax = 0
    while p ** (kmax + 1) <= N:
        kmax += 1
    lam = hazewinkel_lambdas(p, vs, kmax)
    S = max(0, max(-vp(x, p) for x in lam if x != 0))
    M = A(N, p) + 25
    K = M + S
    mK, mM = p ** K, p ** M
    phiN = (list(phi) + [0] * (N + 1))[: N + 1]
    phiK = [x % mK for x in phiN]
    # scaled logarithm LF[n] = p^S l_{F,n} mod p^K  (p^S lambda_k is p-integral)
    LF = [0] * (N + 1)
    for k in range(kmax + 1):
        if lam[k] == 0:
            continue
        cf = to_res(lam[k] * p ** S, mK)
        pk = s_pow(phiK, p ** k, N, mK)
        for i in range(N + 1):
            LF[i] = (LF[i] + cf * pk[i]) % mK
    # l_F' = n l_{F,n} t^(n-1): n LF[n] is divisible by p^S because l_F' is integral
    dl = []
    for nn in range(1, N + 1):
        x = (nn * LF[nn]) % mK
        assert x % p ** S == 0, "l_F' not integral"
        dl.append((x // p ** S) % mM)
    dl.append(0)
    v = s_inv(dl, N, mM)
    X = rows(v, N, mM)
    res = {}
    # [p]_F exactly to degree q: phi^-1 o [p]_G o phi
    lG = [Fr(0)] * (q + 1)
    for k in range(kmax + 1):
        if p ** k <= q:
            lG[p ** k] = lam[k]
    pG = p_series(lG, p, q)
    phq = (list(phi) + [0] * (q + 1))[: q + 1]
    # [p]_F = phi^{-1}([p]_G(phi(t)))
    inner = s_compose(pG, phq, q)
    pF = s_compose(s_revert(phq, q), inner, q)
    res["H2"] = all(vp(pF[i], p) >= 1 for i in range(1, q)) and all(vp(x, p) >= 0 for x in pF)
    aq = pF[q]
    res["aq"] = aq
    # Theorem 3(1)
    t31 = True
    for k in range(1, kmax + 1):
        val = vp_res(p ** k * LF[p ** k], p, K) - S
        if val < -(-k // 2):
            t31 = False
    res["t31"] = t31
    lp_scaled = LF[p] if p <= N else 0
    res["lp_int"] = lp_scaled % p ** S == 0
    lp = (lp_scaled // p ** S) % mM if res["lp_int"] else 0
    # theta: solve sum_k l_{F,p^k} theta^(p^k) = l_F degree by degree, scaled by p^S.
    # P[mm][n] = [t^n] theta^mm mod p^K, from theta_1..theta_{n-1} (stored mod p^M).
    theta = [0] * (N + 1)
    theta[1] = 1
    P = [[0] * (N + 1) for _ in range(N + 1)]
    for mm in range(1, N + 1):
        P[mm][mm] = 1
    pk_list = [p ** k for k in range(1, kmax + 1)]
    theta_int = True
    for n in range(2, N + 1):
        for mm in range(2, n):
            Pm1 = P[mm - 1]
            s = 0
            for i in range(1, n - mm + 2):
                if theta[i]:
                    s += theta[i] * Pm1[n - i]
            P[mm][n] = s % mK
        s = LF[n]
        for e in pk_list:
            if e <= n:
                s -= LF[e] * P[e][n]
        s %= mK
        if s % p ** S:
            theta_int = False
        theta[n] = (s // p ** S) % mM
        P[1][n] = theta[n]
    res["theta_int"] = theta_int
    res["lp_unit"] = lp % p != 0
    thp = s_pow(theta, p, N, mM)
    psi = [(theta[i] + lp * thp[i]) % mM for i in range(N + 1)]
    psipow = {r: s_pow(psi, r, N, mM) for r in range(1, q)}
    thpow = {r: s_pow(theta, r, N, mM) for r in range(1, q)}
    fmin, fpsi, fu, fmut, fth, naive = [], [], [], [], [], []
    for n in range(1, N + 1):
        r, j, a = r_of(n, p), j_of(n, p), A(n, p)
        vals = [vp_res(X[n][k], p, M) for k in range(1, n + 1)]
        if min(vals) != a:
            fmin.append(n)
        if vals[r - 1] != a:
            naive.append((n, r))
        xv = value_on(X[n], psipow[r], mM)
        if vp_res(xv, p, M) != a:
            fpsi.append(n)
        else:
            u = xv // p ** a
            if want_theorem and (u - to_res((-aq) ** j * c_of(r, p), p)) % p:
                fu.append(n)
            if want_theorem and (u - to_res(aq ** j * c_of(r, p), p)) % p:
                fmut.append(n)
        if vp_res(value_on(X[n], thpow[r], mM), p, M) != a:
            fth.append(n)
    res.update(fmin=fmin, fpsi=fpsi, fu=fu, fmut=fmut, fth=fth, naive=naive)
    return res


LAWS = lambda p: [("L1", [None, 0, 1]), ("L2", [None, p, 1, 1]), ("L3", [None, 3 * p, -1, p + 2, 7]),
                  ("L4", [None, p * p, 1 + p, 5, -3])]
tot = {"lpunit": 0, "combos": 0, "fmin": 0, "fpsi": 0, "fu": 0, "fth": 0, "t31": 0, "theta": 0, "H2": 0}
naive_summary = []
for p, N in ((2, 100), (3, 90), (5, 80), (7, 100)):
    for lname, vs in LAWS(p):
        for cname, phi in coords(p, N, lname):
            res = run_law(p, vs, phi, N)
            tot["combos"] += 1
            tot["lpunit"] += res["lp_unit"]
            ok_h2 = res["H2"] and vp(res["aq"], p) == 0
            tag = "p=%d %s %s n<=%d" % (p, lname, cname, N)
            bad = []
            if not ok_h2:
                bad.append("H2/aq")
            if not (res["t31"] and res["lp_int"]):
                bad.append("Thm3(1)")
            if not res["theta_int"]:
                bad.append("theta")
            for key in ("fmin", "fpsi", "fu"):
                if res[key]:
                    bad.append("%s%s" % (key, res[key][:3]))
            rep.check("Thm 3 %s: (H2), a_q unit, Thm3(1), theta integral, min = A, psi^r witness, unit law"
                      % tag, not bad, ";".join(bad) + (" a_q mod p = %d" % to_res(res["aq"], p)))
            if res["fth"]:
                rep.info("Remark 6.3: theta^r(n) NOT a witness at %s for %s" % (res["fth"][:5], tag))
                tot["fth"] += 1
            naive_summary.append((p, lname, cname, len(res["naive"]), sorted(set(r for _, r in res["naive"]))))
rep.info("combinations with l_p a unit (so theta != psi mod p): %d of %d" % (tot["lpunit"], tot["combos"]))
rep.check("Remark 6.3 observation: theta^r(n) a witness in all %d combinations" % tot["combos"], tot["fth"] == 0,
          "%d combinations with a failure" % tot["fth"])
for p, l, c, cnt, rs in naive_summary:
    if cnt:
        rep.info("naive witness t^r(n) fails at %d orders (residues r = %s): p=%d %s %s" % (cnt, rs, p, l, c))
rep.info("naive witness: failures in %d of %d combinations; residues r(n) seen: %s"
         % (sum(1 for x in naive_summary if x[3]), len(naive_summary),
            sorted(set(r for x in naive_summary for r in x[4]))))

# controls
for p, N in ((2, 60), (3, 60)):
    for name, vs in (("height 1 (v1=1)", [None, 1]), ("height 3 (v1=v2=p, v3=1)", [None, p, p, 1])):
        res = run_law(p, vs, [0, 1, 1], N, want_theorem=False)
        rep.check("control p=%d %s: min != A(n) at some n <= %d" % (p, name, N), len(res["fmin"]) > 0,
                  "%d orders" % len(res["fmin"]))
    res = run_law(p, [None, p, 1, 1], [0, 1, 1, 3, 0, 1, 0, -1], N)
    if p == 3:
        rep.check("control p=3: mutation -a_q -> +a_q detected", len(res["fmut"]) > 0, "%d orders" % len(res["fmut"]))
rep.finish()
