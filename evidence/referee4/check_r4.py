"""AI referee 4: independent exact-arithmetic checks of Remarks 2.6, 2.7(ii)-(iii), 4.3, 5.3.
Own code; Fractions only. Bivariate series stored as dict {(i,j): coeff}, truncated at total degree < N."""
from fractions import Fraction as Fr
from math import factorial, comb
import random, sys

def vp(x, p):
    x = Fr(x)
    if x == 0: return 10**9
    v = 0; a, b = x.numerator, x.denominator
    while a % p == 0: a//=p; v+=1
    while b % p == 0: b//=p; v-=1
    return v

# ---------- univariate (lists, truncated length N) ----------
def mul(a, b, N):
    c = [Fr(0)]*N
    for i, x in enumerate(a[:N]):
        if x:
            for j, y in enumerate(b[:N-i]):
                if y: c[i+j] += x*y
    return c
def compose(a, b, N):  # a(b(t)), b(0)=0
    res = [Fr(0)]*N; pw = [Fr(1)]+[Fr(0)]*(N-1)
    for k in range(N):
        if k>0: pw = mul(pw, b, N)
        if a[k]: res = [r + a[k]*s for r, s in zip(res, pw)]
    return res
def inverse_series(a, N):  # compositional inverse, a = t + ...
    e = [Fr(0)]*N; e[1] = Fr(1)
    for m in range(2, N):
        c = compose(a, e, m+1)[m]
        e[m] -= c
    return e
def deriv(a): return [i*a[i] for i in range(1, len(a))] + [Fr(0)]
def recip(a, N):
    b = [Fr(0)]*N; b[0] = 1/Fr(a[0])
    for m in range(1, N):
        b[m] = -sum(a[i]*b[m-i] for i in range(1, m+1) if i < len(a))/a[0]
    return b

# ---------- logarithms ----------
def honda_log(p, N):
    q = p*p; l = [Fr(0)]*N; k = 0
    while q**k < N: l[q**k] = Fr(1, p**k); k += 1
    return l
def log_from_pseries(p, pser, N):
    """solve l(pser(t)) = p l(t), pser = p t + ..., l = t + ..."""
    l = [Fr(0)]*N; l[1] = Fr(1)
    for m in range(2, N):
        # [t^m] sum_i l_i pser^i = p l_m ; term i=m gives p^m l_m
        s = Fr(0); pw = pser[:]
        powers = {1: pser[:N]}
        for i in range(2, m):
            powers[i] = mul(powers[i-1], pser, N)
        s = sum(l[i]*powers[i][m] for i in range(1, m))
        l[m] = s/(p - p**m)
    return l

# ---------- bivariate law ----------
def law(l, N):
    """F(X,Y) = e(l(X)+l(Y)) truncated total degree < N, as dict."""
    e = inverse_series(l, N)
    # S = l(X)+l(Y)
    S = {}
    for i in range(1, N):
        if l[i]: S[(i,0)] = S.get((i,0),0)+l[i]; S[(0,i)] = S.get((0,i),0)+l[i]
    F = {}; pw = {(0,0): Fr(1)}
    for k in range(1, N):
        pw = bmul(pw, S, N)
        if e[k]:
            for key, v in pw.items(): F[key] = F.get(key, 0) + e[k]*v
    return {k: v for k, v in F.items() if v}
def bmul(A, B, N):
    C = {}
    for (i,j), x in A.items():
        for (a,b), y in B.items():
            if i+j+a+b < N: C[(i+a,j+b)] = C.get((i+a,j+b),0) + x*y
    return C
def bcompose_uni(g, F, N):  # g(F(X,Y)), g univariate list
    res = {}; pw = {(0,0): Fr(1)}
    for k in range(len(g)):
        if k>0: pw = bmul(pw, F, N)
        if g[k]:
            for key, v in pw.items(): res[key] = res.get(key,0)+g[k]*v
    return res

def check_law(name, p, l, N, M):
    q = p*p
    F = law(l, N)
    bad = [k for k, v in F.items() if vp(v, p) < 0]
    print(f"[{name}] p={p}: law integral to total degree {N-1}: {not bad}")
    P = deriv(l)[:N]                      # P = l'
    v = recip(P, N)
    # (2.6.1): P(F) * d_Y F = P(Y)
    PF = bcompose_uni(P, F, N)
    dYF = {(i,j-1): j*c for (i,j), c in F.items() if j>0}
    lhs = bmul(PF, dYF, N-1)
    rhs = {(0,j): P[j] for j in range(N-1) if P[j]}
    diff = {k: lhs.get(k,0)-rhs.get(k,0) for k in set(lhs)|set(rhs)}
    print(f"   (2.6.1) holds to total degree {N-2}: {all(x==0 for x in diff.values())}")
    # Delta_j via coefficient extraction; D = v d/dt
    def D(g): return mul(v, deriv(g), M)
    def Delta(j, g):
        G = bcompose_uni(g, F, N)
        return [G.get((i,j),0) for i in range(M)]
    random.seed(1)
    tests = [[Fr(0)]*k+[Fr(1)]+[Fr(0)]*(M-k-1) for k in range(1, 6)]
    tests.append([Fr(0)]+[Fr(random.randint(-5,5)) for _ in range(M-1)])
    ok = True
    Mc = min(N, M) - q - 3   # valid t-range: need i+j < min(N,M)-1 for all j<=q+1
    for g in tests:
        g = g[:M]
        Dg = D(g)
        for j in range(0, q+1):
            L = [(j+1)*x for x in Delta(j+1, g)]
            R = [Fr(0)]*M
            for a in range(0, j+1):
                if P[a]:
                    dd = Delta(j-a, Dg)
                    R = [r + P[a]*d for r, d in zip(R, dd)]
            if any(L[i] != R[i] for i in range(Mc)): ok = False
    print(f"   (2.6.2) on 6 test series, j<=q, t-degree<{Mc}: {ok}")
    print(f"   P mod t^q zero in degrees 1..q-2: {all(P[i]==0 for i in range(1,q-1))}; P_(q-1) = {P[q-1]} ; P_(q-1)/p = {P[q-1]/p}")
    # q! Delta_q = D^q + (q-1)! P_{q-1} D
    ok2 = True
    for g in tests:
        g = g[:M]
        Dq = g
        for _ in range(q): Dq = D(Dq)
        lhs = [factorial(q)*x for x in Delta(q, g)]
        rhs = [a + factorial(q-1)*P[q-1]*b for a, b in zip(Dq, D(g))]
        if any(lhs[i] != rhs[i] for i in range(Mc)): ok2 = False
    print(f"   q!Delta_q = D^q + (q-1)!P_(q-1) D: {ok2}")
    return F, P, v

def pseries(F, p, N):
    """[p](t) from F (univariate, deg<N)"""
    x = [Fr(0)]*N; x[1] = Fr(1); cur = x[:]
    for _ in range(p-1):
        # F(cur, t)
        res = [Fr(0)]*N
        powc = {0: [Fr(1)]+[Fr(0)]*(N-1)}
        for (i,j), c in F.items():
            if i not in powc:
                m = max(powc); pc = powc[m]
                for k in range(m+1, i+1): pc = mul(pc, cur, N); powc[k] = pc
            tj = [Fr(0)]*N
            if j < N: tj[j] = Fr(1)
            term = mul(powc[i], tj, N)
            res = [r + c*t for r, t in zip(res, term)]
        cur = res
    return cur

def remark53(name, p, l, F, P, N):
    q = p*p
    ps = pseries(F, p, N)
    aq = ps[q]
    # P([p]) [p]' = p P
    lhs = mul(compose(P, ps, N), deriv(ps), N)
    ok = all(lhs[i] == p*P[i] for i in range(N-2))
    pb = q*l[q]/p  # = P_{q-1}/p = p*l_q
    L2 = all(vp(P[i],p) >= 1 for i in range(1, N-1))
    H2 = all(vp(ps[m],p) >= 1 for m in range(1, q))
    zint = all(vp(l[m],p) >= 0 for m in range(2, q))
    print(f"   [5.3] (L2): {L2}; (H2): {H2}; P([p])[p]'=pP: {ok}; a_q={aq}; pb={pb}; v_p(pb-a_q)={vp(pb-aq,p)}; l_m integral m<q: {zint}")

def remark27_43(p, nmax):
    q = p*p
    N = nmax+1
    l = honda_log(p, N); e = inverse_series(l, N)
    A = lambda n: -((-n*p)//(q-1)) - 1
    ek = [Fr(1)]+[Fr(0)]*(N-1)
    X = {}
    for k in range(1, N):
        ek = mul(ek, e, N)
        for n in range(k, N):
            X[(n,k)] = factorial(n)*ek[n]
    bad = 0; eq = 0
    for n in range(1, N):
        r = (n-1) % (q-1) + 1
        for k in range(1, n+1):
            x = X[(n,k)]
            if x == 0: continue
            bound = Fr(vp(factorial(k),p)) + Fr((n-k)*p, q-1)
            if vp(x,p) < bound: bad += 1
        if vp(X[(n,r)],p) == A(n) and vp(factorial(r),p) + (n-r)*p//(q-1) == A(n): eq += 1
        # min over k
        assert min(vp(X[(n,k)],p) for k in range(1,n+1)) == A(n), n
    print(f"[2.7(iii)] p={p}, n<={nmax}: per-monomial bound violations {bad}; equality at k=r(n) and min_k = A(n) at {eq}/{nmax} orders")

def remark43(p, nmax):
    q = p*p
    A = lambda n: -((-n*p)//(q-1)) - 1
    none = []
    for n in range(1, nmax+1):
        found = False
        for k in range(1, n+1):
            if (n-k) % (q-1): continue
            j = (n-k)//(q-1)
            b = comb(n+j-1, j)
            vb = vp(b,p)
            decides = (j <= q) or (vb < q-1+vp(n,p))
            if decides:
                val = -j + vp(factorial(n-1),p) + vp(k,p) + vb
                if val == A(n): found = True; break
        if not found: none.append(n)
    print(f"[4.3] p={p}, n<={nmax}: orders with no leading-term witness: {len(none)}; first: {none[:5]}")

def zcoord_check():
    """Lemma 2.1' via Remark 2.6 in the coordinate z of Theorem 2 (z != t)."""
    for p, N in [(2, 24), (3, 26)]:
        q = p*p
        l = honda_log(p, N)
        phi = [Fr(0)]*N; phi[1] = Fr(1); phi[p] += Fr(1); phi[2] += Fr(p); phi[q+1] = Fr(p)
        l4 = compose(l, phi, N)
        z = [Fr(0)]*N
        for m in range(1, q): z[m] = l4[m]
        l5 = compose(l4, inverse_series(z, N), N)
        print(f"[z-coord] p={p}: z = {[str(c) for c in z[:q]]}, b(z) = {l5[q]} vs l_q(t) = {l4[q]}")
        check_law("Honda o phi, in coordinate z", p, l5, N, N)


if __name__ == "__main__":
    if "--z" in sys.argv: zcoord_check(); sys.exit()
    for p, N, M in [(2, 24, 24), (3, 26, 26)]:
        q = p*p
        l = honda_log(p, N)
        F, P, v = check_law("Honda", p, l, N, M)
        remark53("Honda", p, l, F, P, N)
        ps = [Fr(0)]*N; ps[1] = Fr(p); ps[q] = Fr(1)
        l2 = log_from_pseries(p, ps, N)
        F2, P2, v2 = check_law("LT [p]=pt+t^q", p, l2, N, M)
        remark53("LT", p, l2, F2, P2, N)
        alpha = 3 if p == 2 else 2
        ps3 = [Fr(0)]*N; ps3[1] = Fr(p); ps3[q] = Fr(alpha)
        l3 = log_from_pseries(p, ps3, N)
        F3, P3, v3 = check_law(f"G(alpha={alpha})", p, l3, N, M)
        remark53("G(a)", p, l3, F3, P3, N)
        # Honda in a non-trivial coordinate with (L2): phi(s) = s + p s^2 + s^(q+1)
        phi = [Fr(0)]*N; phi[1] = Fr(1); phi[p] += Fr(1); phi[2] += Fr(p); phi[q+1] = Fr(p)
        l4 = compose(l, phi, N)
        F4, P4, v4 = check_law("Honda o (s+s^p+ps^2+ps^(q+1))", p, l4, N, M)
        remark53("Honda coord", p, l4, F4, P4, N)
    if "--skip" in sys.argv: sys.exit()
    remark27_43(2, 60); remark27_43(3, 60)
    remark43(2, 300); remark43(3, 200)
