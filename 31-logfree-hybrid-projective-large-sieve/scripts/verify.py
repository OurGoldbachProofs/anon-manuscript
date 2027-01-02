#!/usr/bin/env python3
"""Exact finite checks for the large sieve. See MANUSCRIPT.md for error proofs.
No dependence on the proof authors' programs. Single-process, deterministic.
"""
import ast
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import factorial, gcd, isqrt, lcm, prod
from pathlib import Path
import sys

cache = lru_cache(maxsize=None)


def guard():
    if not __debug__:
        raise RuntimeError("This audit requires enabled assertions.")
    tree = ast.parse(Path(__file__).read_text())
    for n in ast.walk(tree):
        assert not isinstance(n, ast.Div)
        if isinstance(n, ast.Constant):
            assert type(n.value) in (str, int, bool, type(None))
        if isinstance(n, ast.Name):
            assert n.id not in ('float', 'complex', 'Decimal', 'eval', 'exec')


def sieve(n):
    yes = bytearray([1]) * (n + 1)
    yes[:2] = bytes(2)
    for p in range(2, isqrt(n) + 1):
        if yes[p]:
            yes[p * p:n + 1:p] = bytes((n - p * p) // p + 1)
    return [p for p in range(2, n + 1) if yes[p]]


@cache
def factor(n):
    assert n > 0
    out = []
    d = 2
    while d * d <= n:
        if not n % d:
            b = 0
            while not n % d:
                n //= d
                b += 1
            out.append((d, b))
        d += 1
    if n > 1:
        out.append((n, 1))
    return tuple(out)


@cache
def phi(n):
    return prod((p - 1) * p**(b - 1) for p, b in factor(n))


@cache
def mobius(n):
    return prod(-1 if b == 1 else 0 for p, b in factor(n))


@cache
def divisors(n):
    ds = [1]
    for p, b in factor(n):
        ds = [t * p**i for t in ds for i in range(b + 1)]
    return tuple(sorted(ds))


@cache
def psi(q):
    return prod(p + 1 for p, _ in factor(q))


def det(x, y):
    return x[0] * y[1] - x[1] * y[0]


def ram(q, a):
    return sum(d * mobius(q // d) for d in divisors(gcd(q, a)))


@cache
def projective_gcd(q, g):
    z = F(1)
    for p, e in factor(q):
        if e == 1:
            z *= F(p if g % p == 0 else -1, p + 1)
        else:
            z *= F(int(g % (p**e) == 0)) - F(int(g % (p**(e - 1)) == 0), p)
    return z


def proj(q, a):
    return projective_gcd(q, gcd(a, q))


@cache
def characters_gcd(q, g):
    return sum(phi(d) * mobius(q // d) for d in divisors(g))


def chars(q, a, b):
    if gcd(q, a[0]*a[1]*b[0]*b[1]) > 1:
        return 0
    return characters_gcd(q, gcd(det(a, b), q))


def diagonal_check(a):
    """Exact PSD test using fraction-free symmetric elimination, allowing null rows."""
    w = [row[:] for row in a]
    n = len(w)
    last = 1
    rank = 0
    for j in range(n):
        p = w[j][j]
        assert p >= 0
        if not p:
            assert not any(w[j][j:])
            continue
        rank += 1
        for u in range(j + 1, n):
            for v in range(u, n):
                x, y = divmod(w[u][v]*p - w[j][u]*w[j][v], last)
                assert not y
                w[u][v] = x
        last = p
    return rank


def line_reps(q):
    units = [u for u in range(q) if gcd(u, q) == 1]
    return sorted({min((u*a % q, u*b % q) for u in units)
                   for a in range(q) for b in range(q) if gcd(a, b, q) == 1})


def scaled(a):
    d = lcm(*(z.denominator for row in a for z in row))
    w = [[int(z*d) for z in row] for row in a]
    assert all(w[i][j] == w[j][i] == a[i][j]*d
               for i in range(len(a)) for j in range(len(a)))
    return w


def projections():
    total = 0
    for q in list(range(1, 33)) + [36, 40, 42, 45, 48, 60, 72, 90]:
        ls = line_reps(q)
        assert len(ls) == prod((p+1)*p**(b-1) for p, b in factor(q))
        p = [[proj(q, det(x,y)) for x in ls] for y in ls]
        add = [[F(ram(q, det(x,y)), q) if gcd(x[1]*y[1], q) == 1 else F(0)
                for x in ls] for y in ls]
        mul = [[F(chars(q,x,y), phi(q)) for x in ls] for y in ls]
        nr = diagonal_check(scaled(p))
        assert nr == prod(p0 if e == 1 else p0**e - p0**(e-2)
                          for p0, e in factor(q))
        for chart, chart_rank in [(add, phi(q)), (mul, characters_gcd(q, q))]:
            diff = [[z-t for z,t in zip(ar, br)] for ar, br in zip(p, chart)]
            assert diagonal_check(scaled(diff)) == nr-chart_rank
        total += len(ls)**2
    print("projective charts q=1..32,36,40,42,45,48,60,72,90 entries", total)
    count = 0
    for q in range(1, 241):
        unitary = [t for t in divisors(q) if gcd(t, q//t) == 1]
        for a in list(range(-27, 28)) + list(divisors(q)):
            z = proj(q, a)*q
            assert z == sum(F(ram(q//v,a), psi(v)) for v in unitary if mobius(v))
            assert ram(q,a) == sum(F(mobius(v)*(q//v), psi(v))*proj(q//v,a)
                                    for v in unitary)
            assert abs(z) <= gcd(q,a)
            count += 1
    print("both unitary inversions, determinant bound", count)
    # L12 as Dirichlet convolution. Include s divisible by all primes of n.
    def ratio(s, d):
        return prod(F(1, p**(2*b)*(1 if s % p == 0 else p+1))
                    for p, b in factor(d))
    for s in (1, 2, 3, 4, 6, 25, 30030, 2**15*3**5):
        for n in range(1, 2049):
            value = sum(F(mobius(n//v), (n//v)**2)*ratio(s,v) for v in divisors(n))
            assert value == (F(mobius(n), n*psi(n)) if gcd(s,n) == 1 else 0)
            assert 0 < ratio(s,n) <= F(1,n*n)
    print("positive multiplier coefficients checked", 8*2048)


# Fixed-point analytic enclosures. All scales, rounded values and errors are integers.
S = 1 << 256
MAT = 1 << 84
RAY = 1 << 22
WIT = 1 << 48


def log_reduced(a, b):
    """Return S log(a/b) rounded down termwise, error <= 2^14 for 1<=a/b<=2."""
    assert b <= a <= 2*b
    z = S*(a-b)//(a+b)
    z2 = z*z//S
    term = z
    r = 0
    for j in range(96):
        r += term//(2*j+1)
        term = term*z2//S
    return 2*r


LN2 = log_reduced(2, 1)


def ln_int(t):
    assert 0 < t and t.bit_length() <= 1 << 17
    h = t.bit_length()-1
    return h*LN2 + log_reduced(t, 1 << h)


def log_rat(a, b):
    return ln_int(a)-ln_int(b)


def atan_inv(d):
    return sum((-1)**i*(S//(d**(2*i+1)*(2*i+1))) for i in range(80))


PI = 16*atan_inv(5)-4*atan_inv(239)


def sinc_fixed(x):
    """Normalized S*sinc(x/S). See MANUSCRIPT.md for the absolute error budget."""
    x = abs(x)
    assert x <= (S << 45)
    if not x:
        return S
    j = max(0, (x-1).bit_length() - 256)
    u = x >> j
    assert u <= S
    z = u*u//S
    c = h = term = S
    for i in range(1, 53):
        term = term*z//(S*(2*i)*(2*i-1))
        c += (-1)**i*term
        h += (-1)**i*(term//(2*i+1))
    for _ in range(j):
        c = max(-S, min(S, c))
        h = max(-S, min(S, h))
        h, c = h*c//S, 2*(c*c//S)-S
    return max(-S, min(S, h))


def transcendental_tests():
    assert 3*S < PI < 22*S//7
    assert 69*S < 100*LN2 < 70*S
    assert (1 << 256)*3 < 3**193
    assert factorial(106) > S*1000
    assert S*16 < 5**161
    eps = 1 << 116
    for j in range(1, 91):
        assert abs(sinc_fixed(j*PI)) < eps
        z = sinc_fixed((2*j-1)*PI//2)
        assert abs(z*(2*j-1)*PI - (-1)**(j-1)*2*S*S) < (S*eps)
    for n in range(1, 129):
        assert abs(ln_int(n)+ln_int(n+1)-ln_int(n*(n+1))) < 1 << 20
    print("fixed-point analytic checks bits=256 Gram bits=84 integer Machin/log/sinc")


def entry(weight, angle):
    assert abs(weight) <= 4
    return weight.numerator*sinc_fixed(angle)*MAT//(weight.denominator*S)


def dot(u, v):
    return sum(x*y for x,y in zip(u,v))


def normalize(v, radius):
    a = max(map(abs, v))
    assert a > 0
    return [(2*radius*x+a)//(2*a) for x in v]


def rq(matrix, v):
    return sum(x*dot(row,v) for row,x in zip(matrix,v))//dot(v,v)


def above_eigen(matrix, bound):
    """Exact positive certificate for bound*I - matrix. Return a trial vector on failure."""
    n = len(matrix)
    a = [[(bound if i == j else 0) - v for j,v in enumerate(row)]
         for i,row in enumerate(matrix)]
    for k in range(n):
        w = a[k]
        p = w[k]
        if p <= 0:
            x = [0]*n
            x[k] = 1 << 128
            for t in range(k-1, -1, -1):
                x[t] = -dot(a[t], x)//a[t][t]
            return normalize(x,WIT)
        # floor corrections plus a diagonal penalty bound the exact next Schur
        # complement from below in the positive-semidefinite order.
        for i in range(k+1,n):
            row = a[i]
            t = w[i]
            for j in range(i,n):
                row[j] -= (w[j]*t)//p
            row[i] -= n-k-1
    return None


def enclose_norm(a,incumbent=0):
    n = len(a)
    assert all(a[j][i] == a[i][j] for i in range(n) for j in range(i))
    if not any(any(row) for row in a):
        return 0, 0, [1]*n
    if incumbent>2*n and above_eigen(a,incumbent-2*n) is None:
        # A lower bound already attained on another block dominates this block.
        return 0,incumbent,[0]*n
    # Comparable estimates for clustered eigenvalues rely on a certificate,
    # never on the convergence of the power iteration alone.
    trials = [[1]*n, [((i+3)**7 % 1907)-953 for i in range(n)]]
    best = None
    for w in trials:
        for j in range(48):
            v = [dot(row,w) for row in a]
            if not any(v):
                break
            w = normalize(v, WIT)
        proposal = rq(a,w),w
        if best is None or proposal[0] > best[0]:
            best = proposal
    low, w = best
    unit = MAT//RAY
    upper = max(sum(map(abs,row)) for row in a)+1
    for iteration in range(80):
        b = low+unit//2 if iteration % 2 == 0 else (low+upper+1)//2
        v = above_eigen(a, b)
        if v is None:
            upper = min(upper,b)
            if upper-low < unit:
                break
        else:
            new = rq(a,v)
            if new > low:
                low,w = new,v
    assert upper-low < unit
    assert rq(a,w) == low
    assert above_eigen(a, upper + 8*n*n + 10) is None
    # The rounded Rayleigh quotient is a floor. Enlarge on both sides
    # to account for the input error and repeated rounded eliminations.
    return low-2*n, upper+8*n*n+10+2*n, w


def out_lo(x):
    return x*RAY//MAT


def out_hi(x):
    return -out_lo(-x)


def spectrum_report(name, rows, width=4):
    lo = max(rows, key=lambda item:item[0])
    hi = max(x[1] for x in rows)
    u, v = out_lo(lo[0]), out_hi(hi)
    assert 0 <= v-u <= width and hi < 32*MAT
    print(name, "blocks", len(rows), "dimension",sum(len(x[2]) for x in rows),
          "top_block",lo[3],"norm_ratio", f"[{u},{v}]/{RAY}")
    return lo


def band(N):
    # All coprime pairs with N/2 < mn <= N. N is integral in these tests.
    for m in range(1,N+1):
        for n in range(N//(2*m)+1, N//m+1):
            if gcd(m,n) == 1:
                yield m,n


def young_gram(qmax, modulus, t, height, xs, full=True, both=True, tag=""):
    assert t > 0 and qmax >= 1 and len(set(xs)) == len(xs)
    qs = [q for q in range(qmax//2+1,qmax+1) if gcd(q,modulus)==1]
    norm = qmax*qmax*t + F(height,modulus)
    cl = defaultdict(list)
    for a,b in xs:
        assert height < 2*a*b <= 2*height and gcd(a,b)==1
        if gcd(a*b,modulus) == 1:
            c = a*pow(b,-1,modulus) % modulus
            cl[c].append((a,b))
    assert cl
    reports = [[],[]]
    done = {}
    classes=sorted(cl,key=lambda c:(-len(cl[c]),c))
    for pos,c in enumerate(classes):
        group=cl[c]
        m = len(group)
        if len(classes)>20 and pos%8==0:
            print("processing classes",pos+1,"of",len(classes))
        reciprocal=pow(c,-1,modulus)
        if full and reciprocal in done:
            assert {(b,a) for a,b in group}==set(cl[reciprocal])
            # Exchange of m,n flips every log and determinant. The centered
            # Gram has even sinc and its arithmetic part is even as well.
            for f in range(2 if both else 1):
                hi=reports[f][done[reciprocal]][1]
                reports[f].append((0,hi,[0]*m,c))
            continue
        done[c]=pos
        ys = [log_rat(a,b) for a,b in group]
        arith = [[0]*m for _ in group]
        new = [((a-c*b)//modulus,b) for a,b in group]
        assert all(gcd(a,b) == 1 for a,b in new) and len(set(new)) == m
        # Compute the arithmetic Gram on the original entries. Compare the
        # projective determinants after the change, including nonunits at q.
        for i,x in enumerate(group):
            for j in range(i+1):
                y = group[j]
                d = det(x,y)
                dd = det(new[i],new[j])
                assert d == modulus*dd
                v = 0
                for q in qs:
                    assert gcd(d,q) == gcd(dd,q)
                    v += chars(q,x,y)
                arith[i][j] = arith[j][i] = v
        for f,interval in enumerate([F(t,2), 2*t] if both else [F(t,2)]):
            # Translate the spectral integral to its center by a diagonal unitary.
            assert interval <= 1 << 46
            coeff = F(interval,norm)
            a = [[0]*m for _ in group]
            for i,y in enumerate(ys):
                for j in range(i+1):
                    if arith[i][j]:
                        angle = (y-ys[j])*interval.numerator//(2*interval.denominator)
                        val = entry(coeff*arith[i][j],angle)
                        a[i][j] = a[j][i] = val
            if not any(any(row) for row in a):
                assert not any(any(row) for row in arith)
            incumbent=max((x[0] for x in reports[f]),default=0)
            lo,hi,w = enclose_norm(a,incumbent)
            reports[f].append((lo,hi,w,c))
    for f,rows in enumerate(reports):
        if not rows:
            continue
        label = "full" if full else "restricted"
        name = f"Young_{label} {tag} {'[-T,T]' if f else '[T/2,T]'}"
        top = spectrum_report(name,rows)
        if (qmax, modulus, t, height) == (13,210,1,35490):
            assert full and sum(map(len,cl.values())) == 13896 and RAY == 4194304
            target = 3278210 if f else 1230317
            assert out_lo(top[0]) == target and out_hi(max(row[1] for row in rows)) == target+1
        if tag == "exact_one":
            ratio = F(2*t if f else F(t,2),norm)
            assert top[0] <= MAT*ratio <= top[1]
            print("exact singleton ratio",ratio)
        if (tag == "show_vector" or modulus.bit_length()>1000) and not f:
            print("integer centered witness in lexicographic pair order", *top[2])
        if not full and qmax==1 and modulus.bit_length()>1000:
            # A subspace Rayleigh quotient is also a full-space lower bound.
            # The full upper bound comes from X2 for every surviving class.
            length=2*t if f else F(t,2)
            upper=one_conductor_upper(t,F(height,modulus),length)
            assert all(v <= MAT*upper for _,v,_,_ in rows)
            assert upper < (F(7,2) if f else F(79,25))
            print("Young_full analytic bound X2 + restricted lower",
                  "[-T,T]" if f else "[T/2,T]",
                  f"[{out_lo(top[0])},{-(-upper*RAY//1)}]/{RAY}")


def one_conductor_upper(t,ell_ratio,length):
    # L=ell_ratio=N/K. Integral width is length. See the finite upper bound in the proof of Theorem 3.
    assert ell_ratio>=1 and 0<length<=4*ell_ratio
    delta_min=F(1-F(1,8*ell_ratio**2),ell_ratio)
    sinc_min=1-F(length**2,96*ell_ratio**2)
    pi_upper=F(PI+(1<<12),S)
    return F(2*pi_upper,(t+ell_ratio)*delta_min*sinc_min**2)


def one_conductor_extremes():
    # These are analytic certificates for all K. They do not need to
    # enumerate the enormous input space. M terms form the explicit vector.
    pimin,pimax=F(PI-(1<<12),S),F(PI+(1<<12),S)
    assert 3<pimin<pimax<F(355,113)
    t=1<<192
    k=prod(sieve(10007))
    scale=1<<48
    for exponent in (384,192,80):
        l=1<<exponent
        n=k*l
        assert n==l*k
        if t<=l:
            m=l//isqrt(t)
            h=1<<30
            assert m>1 and 2*m<l and 4*h*l<=t*m
            # Every m_j is a unit in class 1, in the band by monotonicity.
            first=1+k*((n-1)//k)
            last=first-k*(m-1)
            assert n<2*last<2*first<=2*n and last%k==first%k==1
            err=F(8,h)+2*h*h*(F(1,m)+F(m,l))
            lo=F(l,t+l)*(2*pimin-err)
            hi=one_conductor_upper(t,l,F(t,2))
            if t<l:
                assert 2*pimax-F(1,1<<26)<lo<hi<2*pimin+F(1,1<<26)
            else:
                assert pimax-F(1,1<<27)<lo<hi<F(79,25)
            method=f"X3 M=2^{m.bit_length()-1} H=2^30"
        else:
            width=t//2
            h=1<<136
            delta_min=F(1-F(1,8*l*l),l)
            lo=F(width,t+l)
            hi=F(width+2*h,(t+l)*(1-F(4,pimin*h*delta_min)))
            assert F(1,2)-F(1,1<<50)<lo<hi<F(1,2)+F(1,1<<50)
            method="single input and smoothed box h=2^136"
        print("Young_full analytic bounds all K [T/2,T] Q=1 T=2^192",
              f"N=K*2^{exponent}",method,f"[{lo*scale//1},{-(-hi*scale//1)}]/{scale}")


def hybrid_tests():
    for q,k,t,n,tag in [
        (1,1,F(1),1,"exact_one"),
        (1,210,F(2**40),1,"exact_one"),
        (3,1,F(1),9,"show_vector"),
        (1,1,F(1),64,"archimedean"),
        (4,1,F(1),16,"transition"),
        (8,1,F(1),64,"transition"),
        (11,1,F(1),121,"transition"),
        (5,2,F(3),150,"transition"),
        (3,6,F(1),54,"empty_conductors"),
        (7,6,F(1),294,"transition"),
        (9,10,F(1),810,"transition"),
        (11,30,F(1),3630,"primorial_transition"),
        (13,210,F(1),35490,"primorial_transition"),
        (12,18,F(3,2),96,"endpoint_and_nonunits"),
        (17,1,F(2**32),53,"long"),
        (7,6,F(1,2**18),31,"outside_small_T"),
        (5,1,F(1,512),90,"outside_small_T"),
    ]:
        print("parameters Q K T N",q,k,t,n)
        young_gram(q,k,t,n,list(band(n)),tag=tag)
    for limit,q,t,cnt in [(43,47,4,94),(251,257,1,120),(10007,1,256,128)]:
        primes = sieve(limit)
        k = prod(primes)
        ph = prod(p-1 for p in primes)
        assert all(gcd(q,p) == 1 for p in primes)
        assert all(gcd(j,k) > 1 for j in range(q//2+1,q))
        if limit == 10007:
            assert k > 16*ph
        n = k*q*q*t
        start = (q*t+1)//2
        xs = [(1+k*q*j,1) for j in range(start,start+cnt)]
        assert all(n < 2*a <= 2*n for a,b in xs)
        print("primorial through",limit,"k_bits",k.bit_length(),"k_over_phi_floor_1e6",
              k*10**6//ph,"Q",q,"T",t,"N=kQ^2T")
        young_gram(q,k,F(t),n,xs,False,tag="primorial_block")


def projective_tests():
    for a,r,b,offset in [
        (1, 1, F(1,2**50), 0), (4, 3, F(1,32), -3),
        (7, 6, F(49,36), 0), (9, 3, F(9), 1 << 80),
        (32, 30, F(256,225), -(1 << 200)), (11, 10, F(2**30), 0),
        (15, 17, F(1,2**30),0), (1, 8, F(1,64), 0)
    ]:
        pairs = [(u+offset*v,v) for u in range(-5,10) for v in range(a,2*a)
                 if gcd(u,v)==1]
        if a == 1:
            pairs = [(u,1) for u in range(-42,43)]
        if len(pairs)>132:
            pairs = pairs[::(len(pairs)+131)//132]
        n = len(pairs)
        assert len(set(F(u,v) for u,v in pairs)) == n
        z = F(2,r+F(a*a,r*b))
        traces = []
        for chart in ("additive","projective"):
            mat = [[0]*n for _ in pairs]
            for i,x in enumerate(pairs):
                for j in range(i+1):
                    y = pairs[j]
                    delta = det(x,y)
                    assert abs(2*b*F(delta,x[1]*y[1])) <= (1 << 43)
                    angle = 2*PI*delta*b.numerator//(b.denominator*x[1]*y[1])
                    if chart == "additive":
                        weight = sum(F(ram(q,delta),q) for q in range(r,2*r)
                                     if gcd(q,x[1]*y[1]) == 1)
                    else:
                        weight = sum(proj(q,delta) for q in range(r,2*r))
                    score = entry(z*weight,angle)
                    mat[i][j] = mat[j][i] = score
            low,high,w = enclose_norm(mat)
            traces.append((low,high))
            spectrum_report(f"{chart} A={a} R={r} b={b}",[(low,high,w,0)])
        assert traces[1][1] >= traces[0][0]


def ultra_short():
    # The lower bound uses q=Q alone with all coefficients on d/2 pairs equal to 1.
    assert 2*100*LN2 < 140*S
    for q in [5, 7, 17, 31, 61, 127, 257, 509, 1021, 2039]:
        assert factor(q) == ((q,1),)
        b = q.bit_length()
        d = 1 << ((q*q//b).bit_length()-1)
        assert d*b <= q*q < 2*d*b

        @cache
        def uu(j):
            if not j:
                return 0,1
            x,y = uu(j//2)
            a,c = x*(2*y-q*x), x*x+y*y
            return (c, q*c+a) if j % 2 else (a,c)

        def u(j):
            return uu(j)[0]

        n = u(d-1)
        k = u(d)//q
        assert k == n+u(d-2)//q and k*q == u(d) and gcd(q,k)==1
        assert n < k and q*q*k <= (q*q+1)*n
        assert n.bit_length() <= b*d
        all_indices = d <= 2048
        indices = range(1,d,2) if all_indices else [1, 3, d//2-1, d-3, d-1]
        ys = []
        for i in indices:
            a,z = u(d-i),u(i)
            assert n < a*z*2 <= 2*n and n == a*z+u(i-1)*u(d-i-1)
            assert n*z - u(d)*u(i-1) == a
            assert gcd(d,i) == gcd(i,d-i) == 1
            if d <= 8192:
                assert gcd(a*z,q*k) == gcd(a,z) == 1
            if d <= 512:
                ys.append(log_rat(a,z))
        lower = F(9*(q-2)*d,128*q*q)
        assert lower > F(9*(q-2),256*b)
        print("outside_T q",q,"d",d,"K_bits",k.bit_length(),"indices_checked",len(indices),
              "norm_ratio_lower",lower)
        if ys:
            m = len(ys)
            assert m == d//2 and len(set(ys)) == m
            s = sum(2*sinc_fixed((a-z)//(q*q))-sinc_fixed((a-z)//(2*q*q))
                    for a in ys for z in ys)
            cost = F((q-2)*k,2*q*q*m*(k+n)*S)
            err = m*m*(1 << 125)
            lo,hi = cost*(s-err),cost*(s+err)
            assert lo > lower
            print("all_ones q=Q only [T/2,T] ratio",f"[{lo*RAY//1},{-(-hi*RAY//1)}]/{RAY}")
        uu.cache_clear()
    # The elementary lower bounds tend to infinity without large matrix computations.
    for q in (65537, 2147483647):
        assert factor(q) == ((q,1),)
        b = q.bit_length()
        d = 1 << ((q*q//b).bit_length()-1)
        assert d*b <= q*q < 2*d*b and q>1000*b
        lower = F(9*(q-2)*d,128*q*q)
        print("outside_T parameter-only q",q,"d",d,"norm_ratio_lower",lower)


# Independent enclosures of the inverted density p_0. See MANUSCRIPT.md.
G = 1 << 70
X = 1 << 20
D = 1 << 260


@cache
def table_h0(mantissa, power):
    assert 4096 <= mantissa < 8192
    a = mantissa << max(0,power)
    b = 4096 << max(0,-power)
    assert 0 < a <= 8*b
    y = a*a
    z = 64*b*b-y
    n0 = 192
    start = G//(12*64) + log_rat(8*b,a)*G//S
    # Difference series against the endpoint 8 and a midpoint for the tail.
    t = sum((G*n*z)//((n*n*b*b+y)*(n*n+64)) for n in range(1,n0+1))
    lo = (G*z)//(2*(n0+1)**2*b*b) - (G*z*(64*b*b+y))//(4*n0**4*b**4) - 2
    hi = (G*z)//(2*n0**2*b*b) + 1
    assert 0 <= hi-lo < G//32768
    v = start-t-(lo+hi)//2
    assert v>0
    return v


def approx_h0(w):
    if w >= 8*X:
        return G*X*X//(12*w*w)
    s = w.bit_length()-1
    return table_h0((w*4096)>>s,s-20)


def approx_inverse(w):
    # Returns enclosing rationals for p_0(x)*max(1,x^2) at x=w/X.
    if w >= 2*X:
        t = sum(F(mobius(n),12*n**3) for n in range(1,65))
        diff = F(1,24*64**2) + F(2*X*X,20*w*w)
        return t-diff,t+diff
    n0 = max(32,8*X//w)
    approx = sum(mobius(n)*approx_h0(w*n)//n for n in range(1,n0+1) if mobius(n))
    dy = n0*w
    tail = F(X**2,24*dy**2) + F(X**4,80*dy**4)
    err = F(n0.bit_length()+1,2048)+tail
    scale = max(F(1),F(w*w,X*X))
    return (F(approx,G)-err)*scale,(F(approx,G)+err)*scale


def b1_tests():
    s = t = 0
    vmin, vmax = S,0
    e = 1 << 60
    for n in range(1,32769):
        y = ln_int(n)
        s += mobius(n)*S//n
        t += mobius(n)*y//n
        if n >= 2:
            v = y*s//S-t
            assert 6*(v-e) >= S and 2*(v+e) <= 3*S
            vmin = min(vmin,v)
            vmax = max(vmax,v)
    print("B1 integer endpoints 2..32768 enclosure",f"[{out_lo((vmin-e)*MAT//S)},"
          f"{out_hi(-(-(vmax+e)*MAT//S))}]/{RAY}")
    assert -F(1,27)+F(4,216)+F(21,1331)+F(56,5832) > 0
    assert 180*F(8,15)+30*F(3*22,7*16) < 120
    assert 4*(F(1,12)-F(120-24,720*2)) == F(1,15)
    assert F(4*(120+24),720*16)==F(1,20)
    assert F(1,20*8**4)+F(1,32768)+F(256,G) < F(1,8192)
    assert factorial(20) < 1<<62 and 10**20 < 1<<67
    assert 24*16*6*factorial(9)*2 < (1<<36)
    assert 2*14*20*26 < 1<<14


def grid_check():
    b1_tests()
    lo_min = F(2)
    hi_max = F(0)
    pts = 0
    tail_check = F(1)
    for e in range(-12,16):
        for j in range(128):
            w = (128+j) << (e+13)
            lo,hi = approx_inverse(w)
            # Upper bound for the entire average at either log scale.
            a = max(-e,e+1)
            d_small = 8192
            sub = F(12*(a+2),d_small)
            assert lo > sub and hi <= F(3,2) and d_small < D
            lo_min = min(lo_min,lo-sub)
            hi_max = max(hi_max,hi)
            pts += 1
            if e == -12:
                assert lo > F(9,10)
            if e == 15:
                tail_check = min(tail_check,lo)
                assert lo > F(69,1000) and hi < F(70,1000)
    print("p_0 and both subtracted densities, scaled by max(1,x^2), positive grid",
          pts,"x in [2^-12,2^16) D=8192 and 2^260 enclosure",
          f"[{lo_min*RAY//1},{-(-hi_max*RAY//1)}]/{RAY}",
          "last octave p_0 lower",f"{tail_check*RAY//1}/{RAY}")
    table_h0.cache_clear()


def g0(y):
    return F(y,1+y*y)


def weight_gaps():
    npts = 0
    for j in range(1,129):
        z = 1 << j
        for y in (F(1,1<<80), F(1,z), F(1,3), F(1), F(9,7), F(z), F(1<<80)):
            score = g0(y)-F(g0(z*y)+g0(F(y,z)),z+F(1,z))
            assert 0 < score < g0(y) == g0(F(1,y))
            assert score == F(g0(y)*y*y*(z-F(1,z))**2,
                              (1+z*z*y*y)*(1+F(y*y,z*z)))
            npts += 1
    for d in [2,17,8192,D]:
        def tail(j):
            return F(d*(d+1),(d+j)*(d+j+1))
        assert tail(0) == 1
        for j in list(range(1,2001))+[d,d+1,d*d,d**3]:
            mass = F(2*d*(d+1),(d+j-1)*(d+j)*(d+j+1))
            assert tail(j-1)-tail(j)==mass
            assert 0<mass<=F(8*d*d,(d+j)**3)
            if j<=2000:
                pos = F(mass*4**j,4**j+1)
                neg = F(mass,4**j+1)
                assert pos+neg == mass and pos == 4**j*neg
            for a in (j-1,F(2*j-1,2),F(1000*j-1,1000)):
                p = F(d*d,(d+a)**2)
                assert p <= 2*tail(j-1) and tail(j-1)<=4*p
                assert 1-tail(j-1)+F(8,3*d)<=F(16*(1+a),d)
        # Integrated P_D on each unit interval dominates its right endpoint.
        for a in [1,2,3,17,d,3*d,d**3]:
            assert F(d*d,(d+a)**2) <= F(d*d,d+a-1)-F(d*d,d+a)
    assert F(1,4*720)-F(48*(1<<240),D) > F(1,1<<13)
    for a in [0,1,10,D//4,D-1,D,D+1,D*D,D**3,1<<2000]:
        pd = F(D*D,(D+a)**2)
        assert F(pd,4*720)-F(48*(1<<240)*D**2,(D+a)**3) >= F(pd,1<<13)
    print("symmetric dilation gaps",npts,"discrete tails d=2,17,8192,2^260",
          "and residual lower bounds through log-distance 2^2000")


def divisor_reflection():
    checked = 0
    for n in list(range(1,201))+[256,243,2*3*5*7*11,512,2310*17]:
        for sign in (1,-1):
            a = sign*n
            for t in [F(1,1<<40),F(1),F(17,13),F(1<<50)]:
                # Every grouped coefficient is integral after multiplying by its index.
                s = 160
                lhs = [0]*(s+1)
                rhs = [0]*(s+1)
                for r in range(1,s+1):
                    v = ram(r,a)
                    for m in range(r,s+1,r):
                        lhs[m] += v
                    if n % r == 0:
                        rhs[r] = r
                assert lhs == rhs
                z = sum(g0(F(m,t)) for m in divisors(n))
                assert z == sum(g0(F(m*t,n)) for m in divisors(n))
                checked += 1
    print("signed Ramanujan reflection, 160 coefficients per case",checked)


# Primitive exact arithmetic, using two independent counts.
def slots(a,t):
    return [(v,u) for v in range(a,2*a) for u in range(1,t+1) if gcd(v,u)==1]


def convolution(terms,k):
    ret = {0:1}
    for _ in range(k):
        alt = defaultdict(int)
        for x,w in ret.items():
            for y,c in terms:
                alt[x+y] += c*w
        ret = alt
    return dict(ret)


def layer_data(ds):
    n = len(ds)
    full = lcm(*ds)
    layers = defaultdict(lambda:1)
    nested = False
    for p,e in factor(full):
        prev = tuple(range(n))
        for j in range(1,e+1):
            ids = tuple(i for i,u in enumerate(ds) if u % p**j==0)
            assert len(ids)>=2 and set(ids)<=set(prev)
            nested |= j>1 and ids!=prev
            layers[ids] *= p
            prev = ids
    assert full == prod(layers.values())
    assert all(ds[i] == prod(t for ids,t in layers.items() if i in ids) for i in range(n))
    assert prod(ds) == full**2*prod(t**(len(ids)-2) for ids,t in layers.items())
    return dict(layers),nested


def step_bound(ds,t,order,s=1):
    d = 1
    out = 1
    for cnt,j in enumerate(order):
        g = gcd(ds[j],d)
        step = ds[j]//g
        d *= step
        assert gcd(d//ds[j],step)==1
        if cnt == 1:
            assert gcd(step,s)==1 and g % s == 0
            step *= s
        if cnt:
            out *= (t+step-1)//step
    assert d==lcm(*ds) and len(set(order))==len(ds)==len(order)
    return out


def valuation(a,p):
    e=0
    while not a % p:
        a //= p
        e += 1
    return e


def pair_order(ds,h,adj):
    n=len(ds)
    k=n//2
    groups=defaultdict(lambda:1)
    for p,e in factor(h):
        assert e==1
        vs=[valuation(d,p) for d in ds]
        x=max(range(k),key=vs.__getitem__)
        y=max(range(k,n),key=vs.__getitem__)
        assert vs[x]>0 and vs[y]>0
        assert vs[:k].count(vs[x])>=2 and vs[k:].count(vs[y])>=2
        if vs[y]>vs[x]:
            x,y=y,x
        groups[x,y]*=p
    if h>1:
        i,j=max(groups,key=groups.get)
        s=groups[i,j]
        assert s**(2*k*k)>=h and not (ds[i] % s or ds[j] % s)
        ids=[i,j]
    else:
        s=1
        ids=[0]
    while len(ids)<n:
        choices=set(range(n))-set(ids)
        neighbors=choices & set().union(*(adj[i] for i in ids))
        ids.append(min(neighbors or choices))
    return ids,s,len(groups)


def auxiliary_counts(ds,stats,t,a):
    lay,_=layer_data(ds)
    n=len(ds)
    k=n//2
    den=lcm(*ds)
    u=max(F(1),F(a,t))
    adj=[set() for _ in ds]
    for ids,d in lay.items():
        if d>2*u:
            for i in ids:
                adj[i].update(ids)
    pool=set(range(n))
    comps=[]
    while pool:
        chunk={min(pool)}
        while True:
            other=chunk.union(*(adj[i] for i in chunk))
            if other==chunk:
                break
            chunk=other
        pool-=chunk
        comps.append(chunk)
    c=len(comps)
    common=lay.get(tuple(range(n)),1)
    base=F(a*t**(n-1),den)*u**(c-1)
    assert stats[1] <= step_bound(ds,t,range(n))
    assert stats[1] <= step_bound(ds,t,range(n-1,-1,-1))
    if min(map(len,comps))>=2 and c==k:
        ext=max([1]+[m for ix,m in lay.items() if set(ix) not in comps])
        assert ext<=2*u and stats[1]*ext<=2*4**n*base
    tests=Counter()
    for h,z in stats.items():
        order,s,count=pair_order(ds,h,adj)
        assert z<=step_bound(ds,t,order,s)
        cap=2*3**n*base
        assert z<=cap*min(F(1), F(u,s))
        if common>=u*u:
            assert z*z*s<=cap*cap
        if h>1:
            tests['h>1']+=1
            tests['split ordered pairs']+=int(count>=2)
            tests['unequal maxima']+=int(any(valuation(ds[order[0]],p)>
                                           valuation(ds[order[1]],p) for p,_ in factor(s)))
    return tests


def ordered_multiplicity(g):
    return factorial(len(g))//prod(factorial(z) for z in Counter(g).values())


def equality_tests(a,t,k):
    xs=slots(a,t)
    den=lcm(*(v for v,u in xs))
    conv=convolution([(u*(den//v),1) for v,u in xs],k)
    rows=defaultdict(list)
    for ss in combinations_with_replacement(xs,k):
        ds=tuple(v for v,u in ss)
        ts=tuple(u for v,u in ss)
        x=sum(u*(den//v) for v,u in ss)
        reps=ordered_multiplicity(ss)
        fixing=reps//ordered_multiplicity(ds)
        assert fixing*ordered_multiplicity(ds)==reps
        rows[x].append((ds,ts,reps,fixing))
    assert {x:sum(y[2] for y in block) for x,block in rows.items()}==conv
    assert sum(conv.values())==len(xs)**k
    total=near=permutation=nested=0
    data=defaultdict(Counter)
    weighted=0
    moments=Counter()
    for x,group in rows.items():
        v=den//gcd(den,x)
        assert F(x,den).denominator==v
        for d1,t1,m1,f1 in group:
            for d2,t2,m2,f2 in group:
                ds,ts=d1+d2,t1+t2
                scale=m1*m2
                total+=scale
                weighted+=scale*v
                near+=scale*int(v>=a**k)
                both=prod(d1)*prod(d2)
                assert lcm(*d1)%v == lcm(*d2)%v == 0
                same=d1==d2 and t1==t2
                if same:
                    permutation+=scale
                    assert prod(d1)//v <= prod(gcd(g,h)**2 for g,h in combinations(d1,2))
                labels,flag=layer_data(ds)
                nested+=int(flag)
                pure=cross=large=1
                for ids,d in labels.items():
                    if len(ids)==2:
                        i,j=ids
                        si,sj=1-2*(i>=k),1-2*(j>=k)
                        val=si*ts[i]*(ds[j]//d)+sj*ts[j]*(ds[i]//d)
                        assert val%d==0
                        assert bool(val)==(si==sj or (ts[i],ds[i])!=(ts[j],ds[j]))
                        if si==sj:
                            pure*=d
                        else:
                            cross*=d
                    else:
                        large*=d**(len(ids)-2)
                assert v%cross==0 and both>=v*v*pure*pure*large
                bound=prod(z for ids,z in labels.items() if len(ids)>=4)
                for h in divisors(gcd(prod(d1),prod(d2))):
                    if mobius(h) and gcd(h,v)==1:
                        assert bound%h==0 and prod(d1)%(h*v)==0
                        data[ds][h]+=f1*f2
                moments[ds]+=scale
    assert total==sum(z*z for z in conv.values())
    assert len(xs)**k<=permutation<=factorial(k)*len(xs)**k
    assert (2*a)**k*total>=weighted>=a**k*near
    tests=Counter()
    for ds,st in data.items():
        assert moments[ds]==st[1]*ordered_multiplicity(ds[:k])*ordered_multiplicity(ds[k:])
        tests.update(auxiliary_counts(ds,st,t,a))
    print("energy k A T slots E near nonperm nested_pairs",
          k,a,t,len(xs),total,near,total-permutation,nested)
    return tests,total-permutation,nested


def energy_suite():
    tests=Counter()
    nonperm=nest=0
    for k,a,t in [
        (2,1,5),(2,2,8),(2,3,7),(2,4,6),(2,6,9),(2,7,12),(2,8,5),
        (2,10,18),(2,12,6),(2,14,7),(2,16,14),(2,19,5),
        (3,2,5),(3,3,4),(3,4,5),(3,5,4),(3,6,4),(3,8,3),(3,9,4),
        (4,2,4),(4,3,4),(4,4,3),(4,7,2),(5,3,3),(6,3,2)
    ]:
        c,n,z=equality_tests(a,t,k)
        tests.update(c)
        nonperm+=n
        nest+=z
    assert min(nonperm,nest,tests["h>1"],tests["split ordered pairs"],tests["unequal maxima"])>0
    print("additional congruences, ordered denominator lists",dict(tests))
    for a,t,k in [(2,512,2),(3,129,3),(24,1,4),(7,35,3)]:
        xs=slots(a,t)
        d=lcm(*(v for v,u in xs))
        f=convolution([(u*(d//v),1) for v,u in xs],k)
        assert sum(f.values())==len(xs)**k
        val=sum(y*y for y in f.values())
        nz=sum(y*y for x,y in f.items() if d//gcd(x,d)>=a**k)
        print("convolution only k A T slots E near",k,a,t,len(xs),val,nz)
    assert not slots(7,0)


def partitions(n,r=2):
    if not n:
        yield ()
    for x in range(r,n+1):
        for p in partitions(n-x,x):
            yield (x,)+p


def minor_rank(es):
    return diagonal_check([[len(set(x)&set(y)) for x in es] for y in es])


def rank_interpolation():
    def b(s):
        return 0 if s==2 else (1<<s)-1-2*s
    tested=0
    for k in range(2,17):
        n=2*k
        all_pairs=[(0,1),(1,2),(0,2)]+[(0,j) for j in range(3,n)]
        tree=[(0,j) for j in range(k,n)]+[(i,k) for i in range(1,k)]
        assert minor_rank(all_pairs)==n and minor_rank(tree)==2*k-1
        assert k*k-len(tree)==(k-1)**2
        m=(1<<n)-n-1
        assert m-len(all_pairs)==b(n)
        if k==2:
            assert b(n)==7 and k*k-len(tree)==1
        for s in range(2,n+1):
            for u in range(s+1):
                assert 4*max(0,(u-1)*(s-u-1)) <= (s-2)**2
        alpha=F(k-1,4*(b(n)+1))
        assert alpha<F(1,2)
        assert F(alpha,k-1)+F(b(n),b(n)+1)<1
        for partition in partitions(n):
            c=len(partition)
            if c==1 or c==k:
                continue
            bb=sum(map(b,partition))
            bp=sum(F((s-2)**2,4) for s in partition)
            upper=b(2*(k-c+1))
            assert bb<=upper and bp<=(k-c)**2
            assert F(c-1,k-1)+F(bb,b(n))<1
            assert F(c-1,k-1)+F(bp,(k-1)**2)<1
            assert F(c-1+alpha,k-1)+F(upper+1,b(n)+1)<1
            tested+=1
    print("incidence ranks, log exponents k=2..16, intermediate partitions",tested)


def modular_gauss():
    # Primitive local inputs of an active layer, direct enumeration.
    count=0
    for p in (2,3,5,7,11,13):
        for n in range(2,6):
            s=sum(1 for z in product(range(1,p),repeat=n) if not sum(z)%p)
            assert s>=p**(n-1)-n*p**(n-2)
            assert p*s==(p-1)**n+(-1)**n*(p-1)
            count+=1
    # One CRT crossing grid with four independent pair primes.
    edges=[(0,2),(0,3),(1,2),(1,3)]
    ps=[2,3,5,7]
    d=prod(ps)
    residues=[]
    for z in product(*(range(1,p) for p in ps)):
        vals=[sum(t*(d//p) for e,p,t in zip(edges,ps,z) if i in e)%d for i in range(4)]
        assert (vals[0]+vals[1]-vals[2]-vals[3])%d==0
        for i,x in enumerate(vals):
            assert F(x,d).denominator==prod(p for e,p in zip(edges,ps) if i in e)
        residues.append(vals)
    assert len(set(map(tuple,residues)))==phi(d)
    for coeff in product(range(-2,3),repeat=4):
        # The Galois trace of the normalized Fourier coefficient. It is rational
        # by invariance of the solution set under common unit multiplication.
        folded=sum(ram(d,dot(coeff,x)) for x in residues)
        expected=prod(ram(p,coeff[i]+coeff[j]) for (i,j),p in zip(edges,ps))
        assert folded==phi(d)*expected
        if coeff[0]==coeff[1]==-coeff[2]==-coeff[3]:
            assert expected==len(residues)
        else:
            assert any(coeff[i]+coeff[j] for i,j in edges)
            for (i,j),p in zip(edges,ps):
                r=abs(coeff[i]+coeff[j])
                if r:
                    assert abs(expected)*(p-1)<=r*len(residues)
    print("exact local counts",count,"CRT modular solutions",len(residues),"trace modes",5**4)


def lower_constructions():
    signs=[1,1,-1,-1]
    ps=[p for p in sieve(11000) if p>10000][:11]
    assert len(ps)==11
    for cross in (True,False):
        sets=[tuple(x) for j in range(2,5) for x in combinations(range(4),j)
              if not cross or j==2 and x[0]<2<=x[1]]
        pp=ps[:len(sets)]
        d=prod(pp)
        ds=[prod(p for ids,p in zip(sets,pp) if i in ids) for i in range(4)]
        a=min(ds)
        assert lcm(*ds)==d and max(ds)<2*a
        assert sum(F(1,p) for p in pp)<F(1,100)
        valid=0
        integral=0
        for j in range(1,5001):
            res=[0]*4
            for f,(ids,p) in enumerate(zip(sets,pp)):
                z=0
                for i in ids[:-1]:
                    u=pow(17*j+103*f+5*i,3+i+f,p)
                    res[i]+=u*(ds[i]//p)
                    z+=signs[i]*u
                i=ids[-1]
                res[i]-=signs[i]*z*(ds[i]//p)
            ts=[u%v for u,v in zip(res,ds)]
            if any(gcd(u,v)!=1 for u,v in zip(ts,ds)):
                continue
            ys=[F(u,v) for u,v in zip(ts,ds)]
            x=ys[0]+ys[1]
            assert (x-ys[2]-ys[3]).denominator==1
            integral+=1
            if cross:
                assert x.denominator==d and d>=a*a
            if all(F(1,8)<y<F(3,8) for y in ys):
                assert x==ys[2]+ys[3] and max(ts)<=a
                valid+=1
        assert valid>0 and integral>valid
        print("lower grid active_labels",len(sets),"A",a,"D",d,
              "modular",integral,"positive_real_in_subbox",valid)


def lift_tests():
    count=0
    for h in (1,2,3,4,6,10,12,30):
        for q in (1,2,3,4,6,9,11,15):
            r=h*q
            xs=[(u,v) for v in range(1,21) if gcd(v,r)==1 for u in range(-3,5)
                if gcd(u,v)==1][:37]
            diff=[]
            for x in xs:
                row=[]
                a=x[0]*pow(x[1],-1,r)%r
                for y in xs:
                    b=y[0]*pow(y[1],-1,r)%r
                    t=a-b
                    enlarged=sum(mobius(d)*(r//d) for d in divisors(q) if t%(r//d)==0)
                    if t%h:
                        assert enlarged==0
                    else:
                        z=a%h
                        u=(x[0]-z*x[1])//h
                        w=(y[0]-z*y[1])//h
                        assert gcd(u,x[1])==gcd(w,y[1])==1
                        assert enlarged==h*ram(q,u*y[1]-w*x[1])
                    row.append(enlarged-ram(r,t))
                    count+=1
                diff.append(row)
            diagonal_check(diff)
    print("V1 all-lift identity and PSD checks including noncoprime h,q",count)


def primitive_moment(a,t,k,r,b,signed):
    base=slots(a,t)
    d=lcm(*(v for v,u in base))
    coeff=[(-1 if signed and (v+3*u)%7<3 else 1) for v,u in base]
    idx=[u*(d//v) for v,u in base]
    # All k-tuples grouped before each modulus, with the mask opened.
    mask=defaultdict(Counter)
    dropped=0
    for tup in combinations_with_replacement(range(len(base)),k):
        x=sum(idx[i] for i in tup)
        v=d//gcd(x,d)
        y=prod(base[i][0] for i in tup)
        z=ordered_multiplicity(tup)*prod(coeff[i] for i in tup)
        assert y%v==0
        for h in divisors(y):
            if mobius(h) and gcd(h,v)==1:
                mask[h][x]+=mobius(h)*z
                if h>1:
                    dropped+=1
    coeffs=Counter()
    for q in range(r,2*r):
        current=convolution([(x,c) for x,c,(v,u) in zip(idx,coeff,base) if gcd(v,q)==1],k)
        opened=Counter()
        for h in divisors(q):
            for x,c in mask[h].items():
                if gcd(q,d//gcd(x,d))==1:
                    opened[x]+=c
        assert all(current.get(x,0)==opened[x] for x in set(current)|set(opened))
        pairs=[]
        for x,w in current.items():
            if w:
                y=F(x,d)
                assert gcd(q,y.denominator)==1
                pairs.append((x,w,y.numerator*pow(y.denominator,-1,q)%q))
        pairs.sort()
        for i,(x,wx,u) in enumerate(pairs):
            for y,wy,v in pairs[:i+1]:
                if (u-v)%q:
                    assert x!=y
                coeffs[x-y]+=F((2 if x==y else 4)*wx*wy*ram(q,u-v),q)
    assert coeffs[0]>=0
    center=F(0)
    err=F(0)
    for j,w in coeffs.items():
        if not j:
            center+=w
        else:
            z=F(2*b*j,d)
            assert 0<z<=1<<43
            if z.denominator==1:
                continue
            center+=w*F(sinc_fixed(PI*z.numerator//z.denominator),S)
            err+=abs(w)*F(1<<120,S)
    norm=(a*t)**k*(r+F(a**(2*k),r*b))
    lo,hi=F(center-err,norm),F(center+err,norm)
    assert 0<=lo<=hi and hi-lo<F(1,RAY) and hi<2**24
    if not err:
        assert center==coeffs[0]
        message="exact "+str(lo)
    else:
        message=f"[{lo*RAY//1},{-(-hi*RAY//1)}]/{RAY}"
    print("moment k A T R b signed mask_terms",k,a,t,r,b,signed,dropped,
          "ratio_to_short_terms",message)
    return dropped


def moment_suite():
    count=0
    for a,t,k,r,b,signed in [
        (1,7,2,1,F(1),False),
        (2,3,2,2,F(1,2**30),False),
        (3,4,3,3,F(2,7),True),
        (4,2,4,6,F(49,31),False),
        (6,9,2,4,F(1,2**35),True),
        (6,4,2,12,F(2**35,11),False),
        (4,3,3,10,F(23,2),True),
        (7,3,2,5,F(17,3),False),
        (2,40,2,2,F(6),False),
        (2,16,3,1,F(6),False),
        (5,5,2,17,F(lcm(*range(5,10))),False),
        (2,3,4,4,F(6),True)
    ]:
        count+=primitive_moment(a,t,k,r,b,signed)
    assert count>0
    assert sum(mobius(h) for h in divisors(gcd(2,2*2)))==0 and gcd(1,2)==1
    print("lost unit mask example 1/2+1/2=1 at r=2 verified")


def transform_bounds():
    # Pointwise sufficient conditions for positivity, independent of the
    # large constants in the all-scale argument. These bounds hold for every xi.
    k0=1<<96
    assert F(1,720)-F(12*4110,D)>F(1,1000)
    assert F(16*4110,D)<F(1,2)
    assert (1-F(16,D))*F(3,4)-F(1,2)>F(1,6)
    assert F(9,25)>F(1,3)
    assert F(1536,1<<18)<F(1,30)
    for e in [-4096,-1024,*range(-40,41),1024,4096]:
        for j in range(16):
            x=F((16+j)<<max(0,e),16<<max(0,-e))
            assert 130*(1+36*x*x)>=1+64*(x+1)**2
    small=large=0
    for e in [-4096,-2048,-512,*range(-96,129),512,2048,4096]:
        for j in range(32):
            n=(32+j)<<max(0,e)
            l=32<<max(0,-e)
            for a in range(4,65):
                # lambda=n/l, d=a/32, m=(32*n)/(a*l).
                if n<=l*(1<<18):
                    m1,m2=32*n,a*l
                    assert m1*m2*l*k0 > 260000*max(m1*m1,m2*m2)*2*n
                    small+=1
                else:
                    assert min(n,l*k0)>30*1536*l
                    large+=1
    print("uniform-in-frequency positivity inequalities for F# at B/L0=2^96",
          "small",small,"large",large,"both schemes lambda exponents -4096..4096")


def exact_two():
    # T=pi/log 2, N=2/log 2, Q=K=1. Display (1.3) has precisely two inputs.
    assert 2*(LN2+(1<<14)) < 2*S < 3*LN2
    assert PI>LN2+(1<<16)
    assert list(band(2))==[(1,2),(2,1)]
    # After multiplication by 2 log 2 the Gram is pi I plus a Hermitian
    # off-diagonal with entries -2i and 2i from the two endpoint phases.
    jump=(-1)**2-(-1)**1
    for sign in (-1,1):
        # Realification in order Re(1),Im(1),Re(2),Im(2).
        v=(1,0,0,sign)
        image=(jump*v[3],-jump*v[2],-jump*v[1],jump*v[0])
        assert image==tuple(sign*2*x for x in v)
    num=(1,jump)
    denom=(2,4)
    assert all(F(n,d)==F(1,2) for n,d in zip(num,denom))
    assert abs(sinc_fixed(PI//2)*PI-2*S*S) < S*(1<<116)
    print("Young_full Q=K=1 T=pi/log(2) N=2/log(2) [T/2,T]",
          "two-input maximizer (1,i) exact norm_ratio",F(1,2))


def character_checks():
    # Directly construct homomorphisms to the group of phi(q)-th roots,
    # represented by exponents. No cyclicity of the full unit group is assumed.
    nchar=nprim=ntest=0
    for q in [*range(1,37),40,45,48,60,72]:
        units=[u for u in range(q) if gcd(u,q)==1]
        m=len(units)
        assert phi(q)==m
        tables=[{1%q:0}]
        while len(tables[0])<m:
            v=next(u for u in units if u not in tables[0])
            t=v
            j=1
            while t not in tables[0]:
                t=t*v%q
                j+=1
            new=[]
            for table in tables:
                for z in range(m):
                    if j*z%m==table[t]:
                        ext={u*pow(v,i,q)%q:(w+i*z)%m for u,w in table.items()
                             for i in range(j)}
                        assert len(ext)==len(table)*j
                        new.append(ext)
            tables=new
        assert len(tables)==m==len({tuple(c[u] for u in units) for c in tables})
        assert all(c[x*y%q]==(c[x]+c[y])%m for c in tables for x in units for y in units)
        primitive=[c for c in tables if all(any((u-1)%(q//p)==0 and c[u] for u in units)
                                           for p,e in factor(q))]
        nchar+=m
        nprim+=len(primitive)
        for x in units:
            for y in units:
                for family,target in ((tables,m*int(x==y)),(primitive,chars(q,(x,1),(y,1)))):
                    counts=Counter((c[x]-c[y])%m for c in family)
                    assert all(counts[z*b%m]==v for z,v in counts.items()
                               for b in range(m) if gcd(b,m)==1)
                    assert sum(v*ram(m,z) for z,v in counts.items())==phi(m)*target
                    ntest+=1
    # Changing the individual character arguments can destroy a unit.
    assert chars(3,(1,1),(1,1))==1 and chars(3,(0,1),(0,1))==0
    print("direct finite character tables, primitive tables, pair sums",nchar,nprim,ntest)


def window_sweep():
    # Window length log(h). Exactly track the product of successive ratios
    # to recover integrated mass without numerically evaluating a logarithm.
    windows=ties=0
    for n,k,h in [(6,1,F(3,2)),(25,2,F(5,3)),(100,1,F(3,2)),
                  (64,1,F(2)),(150,2,F(3,2)),(294,6,F(2)),(3630,30,F(2)),
                  (121,1,F((1<<40)+1,1<<40)),(31,2,F(5,2))]:
        parts=defaultdict(list)
        for a,b in band(n):
            if gcd(a*b,k)==1:
                parts[a*pow(b,-1,k)%k].append((a,b))
        for c,group in parts.items():
            adds=defaultdict(set)
            drops=defaultdict(set)
            for i,(a,b) in enumerate(group):
                adds[F(a,b*h)].add(i)
                drops[F(a,b)].add(i)
            events=sorted(set(adds)|set(drops))
            live=set()
            total=F(1)
            for j,z in enumerate(events):
                live.update(adds[z])
                ties+=int(bool(adds[z] and drops[z]))
                active=[group[i] for i in live]
                assert active and max(b for a,b in active)**2<=2*h*min(b for a,b in active)**2
                low=min(b for a,b in active)
                assert all(low<=b<4*low for a,b in active)
                for a,b in active:
                    assert z<=F(a,b)<=z*h and (a-c*b)%k==0
                    assert gcd((a-c*b)//k,b)==1
                assert drops[z]<=live
                live-=drops[z]
                windows+=1
                if j+1<len(events):
                    total*=F(events[j+1],z)**len(live)
            assert not live and total==h**len(group)
    assert ties>0
    print("exact log-window endpoint sweep, coincident add/drop events",windows,ties)


def check_source():
    import re
    tex = (sys.stdin.read() if "--stdin" in sys.argv else
           (Path(__file__).resolve().parent.joinpath("paper/main.tex")).read_text())
    assert r"\author{Anon.}" in tex and r"\end{document}" in tex
    forbidden = r"isoplex|torsira|moark|codex|antigravity|factgraph|wave\s*[345]|11433|11260|probe|/Volumes/|/Users/|/home/|/tmp/|macos|linux|apple m\d|cpu|pro500|agent_board|control_plane|\.sqlite|\\boxed|\?\?"
    assert not re.search(forbidden,tex,re.I)
    assert tex.count(r"\begin{theorem}") == 4
    assert re.search(r"\\end\{abstract\}\s*\\tableofcontents",tex)
    print("Manuscript anonymity and structure OK")


def main():
    guard()
    if len(sys.argv)==1 or sys.argv[1:]==["--dry"]:
        assert ln_int(2)==LN2 and gcd(210,13)==1
        assert proj(72,-6)==proj(72,6) and ram(1,0)==phi(1)==1
        assert F(3,4)<F(1) and slots(1,1)==[(1,1)]
        check_source()
        print("DRY OK (syntax and sentinels only)")
        return
    if sys.argv[1:] not in (["--full"],["--full","--stdin"]):
        raise SystemExit("use --dry or --full")
    from os import getpriority,PRIO_PROCESS
    nice=getpriority(PRIO_PROCESS,0)
    assert nice>=12
    print("Large sieve verification | single process | nice",nice,"| int and Fraction only")
    print("Intervals [x,y]/q include both endpoints. 'restricted' gives a subspace norm.")
    transcendental_tests()
    projections()
    character_checks()
    window_sweep()
    weight_gaps()
    grid_check()
    transform_bounds()
    divisor_reflection()
    lift_tests()
    rank_interpolation()
    modular_gauss()
    lower_constructions()
    energy_suite()
    moment_suite()
    projective_tests()
    ultra_short()
    exact_two()
    hybrid_tests()
    one_conductor_extremes()
    check_source()
    print("PASS")


if __name__=="__main__":
    main()

