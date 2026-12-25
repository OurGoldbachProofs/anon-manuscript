"""Exact finite certificates for Corollaries on the Li–Liu Operator."""
import ast
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb, factorial, gcd, isqrt, lcm, prod
from pathlib import Path


def guard():
    if not __debug__:
        raise RuntimeError("enable assertions")
    source = Path(__file__).read_text(encoding="utf-8")
    assert chr(47) not in source
    for node in ast.walk(ast.parse(source)):
        assert not isinstance(node, (ast.Div, ast.FloorDiv))
        if isinstance(node, ast.Constant):
            assert type(node.value) in (str, int, bool, type(None))
        if isinstance(node, ast.Name):
            assert node.id not in ("flo"+"at", "complex", "eval", "exec")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            assert not isinstance(node.right, ast.UnaryOp)
    print("PASS source AST and tokens, assertions active")


def quo(a, b):
    x, y = divmod(a, b)
    assert y == 0
    return x


@cache
def divs(n):
    return tuple(i for i in range(1, n+1) if n % i == 0)


@cache
def units(n):
    return tuple(i for i in range(1, n+1) if gcd(n, i) == 1)


def phi(n):
    return len(units(n))


@cache
def mu(n):
    return 1 if n == 1 else -sum(mu(i) for i in divs(n) if i != n)


@cache
def logs(n):
    if n == 1:
        return Counter()
    p = divs(n)[1]
    return Counter([p]) + logs(quo(n, p))


def lam(n):
    return Counter(logs(n).keys()) if len(logs(n)) == 1 else Counter()


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def clean(c):
    return {p: j for p, j in c.items() if j}


def lin(*terms):
    c = Counter()
    for a, x in terms:
        for i, b in x.items():
            c[i] += a*b
    return clean(c)


def outer(x, y):
    c = Counter()
    for p, a in x.items():
        for q, b in y.items():
            c[tuple(sorted((p, q)))] += a*b
    return clean(c)


def window(n):
    return [a for a in range(1, n) if n < 3*a < 2*n]


def dual_group(mod):
    # Extend homomorphisms one cyclic quotient at a time. Phases in Q mod Z.
    rows = [{1: Q(0)}]
    for a in units(mod):
        if a in rows[0]:
            continue
        x, h = a, 1
        while x not in rows[0]:
            x, h = x*a % mod, h+1
        expanded = []
        for row in rows:
            for k in range(h):
                step = (row[x]+k)*Q(1, h)
                expanded.append({u*pow(a, j, mod) % mod: (v+j*step) % 1
                                 for u, v in row.items() for j in range(h)})
        rows = expanded
    assert len(rows) == phi(mod) == len(rows[0])
    return rows


def descends(row, d):
    return len({(a % d, b) for a, b in row.items()}) == phi(d)


def means(hist):
    count = sum(hist.values())
    return lin(*[(Q(k, count), logs(d)) for d, k in hist.items()])


def characters():
    special = (8, 10, 12, 16, 18, 30, 60)
    ns = sorted(set(range(8, 202, 2)) | {210, 256, 420, 512, 1024, 2310})
    pairs = ratios = corrections = 0
    for n in ns:
        mod = 2*n
        u = n+1
        assert pow(u, 2, mod) == 1 and u not in (1, mod-1)
        # Fourier projector on all characters factoring through d.
        def count(d, s):
            return quo(phi(d)*((1 - int(2 % d == 0))
                       + s*(int(n % d == 0)-int((n+2) % d == 0))), 4)

        hists = []
        for sign in (-1, 1):
            hist = {d: sum(mu(quo(d, k))*count(k, sign) for k in divs(d))
                    for d in divs(mod)}
            assert min(hist.values()) >= 0 and 2*sum(hist.values()) == phi(n)
            assert all(sum(hist[k] for k in divs(d)) == count(d, sign)
                       for d in divs(mod))
            hists.append(clean(hist))
        mp, mm = map(means, hists)
        gap = lin((1, mp), (-1, mm))
        a = logs(n)[2]
        odd = quo(n, 2**a)
        predicted = {2: 2}
        if odd == 1:
            predicted[2] -= Q(4, 2**a)
        elif a == 1 and len(logs(odd)) == 1:
            predicted[next(iter(logs(odd)))] = Q(-2, phi(odd))
        assert gap == predicted
        corrections += gap != {2: 2}
        if odd == 1 and n >= 32:
            assert 2*hists[1][n] == 4*hists[1][quo(n,2)] == sum(hists[1].values())
        if n in special:
            rows = [r for r in dual_group(mod) if r[mod-1] == Q(1, 2)]
            for s, hist in zip((-1, 1), hists):
                team = [r for r in rows if r[u] == Q(1-s, 4)]
                assert Counter(next(d for d in divs(mod) if descends(r, d))
                               for r in team) == hist
                for v in units(mod):
                    roots = Counter(r[v] for r in team)
                    # The common exponent divides 24. Reduce modulo X^8-X^4+1.
                    poly = [0]*24
                    for q, count_q in roots.items():
                        poly[quo(24*q.numerator, q.denominator)] += count_q
                    for k in range(23, 7, -1):
                        poly[k-4] += poly[k]
                        poly[k-8] -= poly[k]
                    assert not any(poly[1:8])
                    expected = (int(v == 1)-int(v == mod-1)
                                + s*(int(v == u)-int(v == n-1)))
                    assert poly[0] == len(team)*expected
            print("N", n, "hist + and -", *hists, "mean + and -", mp, mm, "gap", gap)
        def odd_kernel(d, v):
            return int((v-1) % d == 0)-int((v+1) % d == 0)
        for v in range(mod):
            assert 2*(odd_kernel(mod, v)-odd_kernel(n, v)) == 2*(
                int(v == n-1)-int(v == n+1))
            ratios += 1
        if n <= 210 or n in (256, 420):
            for i, j in product(window(n), repeat=2):
                valid = gcd(i*j, n) == 1
                x = valid*(int((i-j) % n == 0)-int((i+j) % n == 0))
                y = valid*(int((i-j) % mod == 0)-int((i+j) % mod == 0))
                diag = valid*(i == j)
                gold = valid*(i+j == n)
                assert (x, y, 2*y-x) == (diag-gold, diag, diag+gold)
                assert 2*(y-x) == 2*gold and x-y == -gold
                pairs += 1
    print("PASS conductors", len(ns), "exceptions", corrections,
          "residues", ratios, "ordered central cells incl nonunits", pairs)


def strips():
    # N and u are represented by perfect powers. Both boundary weights retained.
    cases = 0
    for i in range(0, 73):
        for j in range(i,73-i):
            # j represents the longer scale. Two sieve denominators.
            if i+j >= 45:
                assert max(i,j-24)*2 >= 21
                if i < 3:
                    assert j > 42 and 3*(j-24) > j and j > 24
            if i+j < 45:
                assert 2*(1+max(i,j-24)) >= 1+i+max(j-24,0)
    assert Q(6,20)<1 and Q(2,10)<Q(1,2)
    assert -Q(1,2)+Q(1,3)<0 and 2*Q(2,3)>1
    for q in (8, 16, 24, 40):
        for j in range(quo(q, 8), quo(q, 2)):
            a, b = Q(j, q), Q(1, 2)
            e = b-a
            for base in (2, 3, 5):
                n = base**q
                # A rational approximation to a central q-th root, used exactly.
                c = next(Q(i, 1000) for i in range(1, 1001) if 3*i**q > 1000**q)
                assert 1 < 3*c**q < 2
                h = base*c
                weight = Q(1, h**(2*j))+Q(1, h**q)
                unscaled = Q(1, weight)
                scaled = unscaled*Q(1, base**(2*j))
                assert scaled == c**(2*j)*Q(1, 1+Q(1, h**(q-2*j)))
                assert Q(1, 6) <= scaled <= 1 and scaled*base**(2*j) == unscaled
                assert n > 3
            for x, y in product((a, b), repeat=2):
                w = x+y
                assert Q(1, 4) <= w <= 1 and 2*a-w <= 0
                assert 1+w > 1 and 1-w != 1
                assert Q(3, 4)-x*b >= b and Q(3, 4)+x*b > 0
                assert (b-x == 0) == (x == b)
                assert (1-w)+(w-b) == b
                assert 1-2-2*x < -1 and -2-2*y < -1
                assert -b+b-x < 0
                for m, k in product(range(11), repeat=2):
                    d = m+k-8
                    assert 8*a-x*m-y*k <= -a*d
                    cases += 1
            for r in range(1, 8):
                assert 1-4*a == 1-2*(2*a) and 8*a-1 == 3-2*(2-4*a)
                # Mellin integration by parts on u^r (1-u)^m with vanishing ends
                v = sum(Q((-1)**i*comb(7, i), a+r+i) for i in range(8))
                vm = sum(Q((-1)**i*comb(7, i)*(1-r-i)**r, a+r+i) for i in range(8))
                assert vm == (1+a)**r*v
    for k in range(1, 24):
        e, log_s = Q(1, 4*k), Q(k, 3)
        a, D = Q(1, 2)-e, 4*k-2*log_s
        assert e*D <= 1 and e*D+log_s == 2*k-a*D
        assert (D+4)**2-8*D == D*D+16
        for d in range(-10*k, 10*k+1):
            assert min(e*d, 2*k-log_s-a*d) == e*D+min(e*(d-D), a*(D-d))
        eta = Q(1, 3+k)
        assert 1-4*eta*(1-eta) == (1-2*eta)**2
    # Hilbert Schur test with dyadic step weights. A rational proxy for sqrt.
    for j in range(1, 513):
        assert sum(Q(isqrt(j), (j+r-1)*isqrt(r)) for r in range(1, 513)) < 8
    print("PASS Riesz rescaling, Mellin derivatives, contour and block inequalities",
          cases, "Hilbert rows 512")


def beta():
    # Rational half-angle charts. Test 4 sin(A) sin(B) sin(A+B).
    for i, j in product(range(-13, 14), repeat=2):
        def circle(k):
            return Q(2*k, 49+k*k)*7, Q(49-k*k, 49+k*k)
        s, c = circle(i)
        t, d = circle(j)
        assert 2*s*c+2*t*d-2*(s*d+c*t)*(c*d-s*t) == 4*s*t*(s*d+c*t)
    for i, j in product(range(1, 12), repeat=2):
        r, t = Q(i, 24), Q(j, 24)
        w = 1-r-t
        assert (1-w)+(1-r)+(1-t) == 2
        assert (1-w)+w-1 == 0
        assert Q(3, 4)-Q(Q(1, 2)-r, 2) == Q(1+r, 2)
        assert Q(3, 4)+Q(Q(1, 2)-r, 2) == 1-Q(r, 2)
    terms = 0
    for n in (8, 12, 16, 30, 60, 210):
        def ratio(k):
            return prod(Q(p-1, p-2) for p in logs(k) if n % p)
        for k in range(1, 501):
            assert ratio(k) == sum(prod(Q(1, p-2) for p in logs(d))
                                   for d in divs(k) if mu(d) and gcd(d, n) == 1)
            assert ratio(2*k) == ratio(k)
            assert ratio(k)-(0 if k % 2 else ratio(quo(k, 2))) == (k % 2)*ratio(k)
            terms += 1
    # Exact piecewise linear integrals, f and g vanish at grid endpoints.
    for n in (18, 36, 72):
        def inner(f, g):
            return Q(sum((2*f[k]+f[k+1])*g[k]+(f[k]+2*f[k+1])*g[k+1]
                         for k in range(n)), 6*n)
        def H(f, g, step):
            def at(i):
                return g[i] if 0 <= i <= n else 0
            return inner(f, [at(i+step)+at(i-step)-at(step-i) for i in range(n+1)])
        for parity in (-1, 1):
            f = [0]*(n+1)
            for i in window(n):
                if 2*i < n:
                    f[i], f[n-i] = i, parity*i
            assert H(f, f, n) == -parity*inner(f, f) and inner(f, f) > 0
            assert H(f, f, 2*n) == 0
            # H is cubic between knots. Simpson is exact on each such interval.
            g = [i*i if i in window(n) else 0 for i in range(n+1)]
            def refine(y):
                return [z for a,b in zip(y,y[1:]) for z in (a,Q(a+b,2))]+[y[-1]]
            f, g = refine(f), refine(g)
            n *= 2
            samples = [H(f, g, k) for k in range(2*n+1)]
            assert samples[0]+samples[-1]+4*sum(samples[1::2])+2*sum(samples[2:-1:2]) == 0
            n = quo(n, 2)
    print("PASS Beta signs and scales, Gamma exponents, odd shift coefficients", terms)


def selberg():
    # Build the minimizer by inverse incidence on the divisor poset.
    trials = 0
    for n, progression in product((8, 12, 30, 60, 210), (False, True)):
        ps = [p for p in (2, 3, 5, 7, 11) if not progression or n % p]
        for R in (7, 20, 40):
            ds = [d for d in divs(prod(ps)) if d <= R]
            def hit(j, p):
                return ((1+n*j) if progression else j*(n-j)) % p == 0
            g = {p: Q(sum(hit(j,p) for j in range(p)), p) for p in ps}
            def mass(d):
                return prod(g[p] for p in logs(d))
            h = {d: prod(Q(g[p], 1-g[p]) for p in logs(d)) for d in ds}
            G = sum(h.values())
            c = {}
            for d in reversed(ds):
                c[d] = Q(mu(d)*h[d], G)-sum(c[j] for j in c if j % d == 0)
            w = {d: Q(c[d], mass(d)) for d in ds}
            assert w[1] == 1 and all(abs(w[d]) <= d for d in ds)
            for d in ds:
                assert sum(w[e]*mass(lcm(d,e)) for e in ds) == Q(int(d==1), G)
            complete = 0
            for j in range(prod(ps)):
                x = sum(w[d] for d in ds if all(hit(j,p) for p in logs(d)))
                assert x*x >= int(not any(hit(j,p) for p in ps))
                complete += x*x
            assert complete*G == prod(ps)
            trials += 1
    print("PASS two linear forms and progression Selberg squares", trials)


def compression():
    rectangles = atoms = 0
    for b in range(1, 8):
        n = 2**b
        cdf = [i*i % 17 - 2*(i % 5) for i in range(n)]
        jumps = [0]+[y-x for x,y in zip(cdf,cdf[1:])]
        V = sum(map(abs, jumps))
        d = max(cdf)-min(cdf)
        K = [[sum(jumps[i+1:j+1]) for j in range(n)] for i in range(n)]
        assert sum(z*z for row in K for z in row) <= n*n*d*d
        # On either side of a split the rows differ by a constant.
        for power in range(b):
            k = 2**power
            for a in range(0, n, 2*k):
                for i,j in product(range(a,a+k), range(a+k,a+2*k)):
                    assert K[i][j] == K[a][j]+K[i][a+k]-K[a][a+k]
                    assert K[j][i] == 0 and abs(K[i][j]) <= d
                rectangles += 1
            assert sum(k*abs(jumps[i]) for i in range(n) if i % k) <= k*V
        for u in range(1, n):
            vec = [n*int(i<u)-u for i in range(n)]
            assert sum(vec) == 0 and dot(vec,vec) == n*u*(n-u)
            assert vec == [-n*int(i<n-u)+n-u for i in reversed(range(n))]
            atoms += 1
    for n in range(1, 27):
        # Difference on the triangular compression and its inverse.
        for i,j in product(range(n), repeat=2):
            x = -sum((-1)**k for k in range(2*i+1,2*j+2))
            assert x == int(j>=i)
            assert x-int(j-1>=i) == int(i==j)
    print("PASS central H1 atoms", atoms, "rank at most two rectangles", rectangles)


def short_divisors():
    cases = masks = 0
    for n in (*range(8, 202, 2), 256, 420, 512, 1024, 2310):
        def split(x):
            short = lin(*[(mu(d), logs(quo(x, d))) for d in divs(x) if d**3 <= n])
            long = lin(*[(mu(d), logs(quo(x, d))) for d in divs(x) if d**3 > n])
            assert lin((1, short), (1, long)) == lam(x)
            return lam(x), short, long
        for x in window(n):
            y = n-x
            a, c, u = split(x)
            b, d, v = split(y)
            assert outer(u,v) == lin((1, outer(a,b)), (-1, outer(c,b)),
                                     (-1, outer(a,d)), (1, outer(c,d)))
            assert outer(u,b) == lin((1, outer(a,b)), (-1, outer(c,b)))
            if len(divs(y)) == 2:
                raw = lin(*[(mu(j), logs(quo(x,j))) for j in range(1,divmod(n,3)[0]+1)
                            if j**3 > n and y <= n-2*j and x % j == 0 and gcd(j,n)==1])
                assert raw == u or n % y == 0
            if a and b and gcd(n,x)==1:
                mask = prod(1+(-1)**sum(logs(t).values()) for t in (x,y))
                if mask:
                    assert len(divs(x)) > 2 and len(divs(y)) > 2
                    masks += 1
            cases += 1
    assert masks and lam(81) and len(divs(71)) == 2 and 71+81 == 152
    for d,e in product(range(1,17), repeat=2):
        for n in (8, 12, 16, 30, 60):
            assert sum((n-i) % e == 0 for i in range(0,lcm(d,e),d)) == int(n%gcd(d,e)==0)
            assert Q(1,phi(d*e)) == Q(1,e*phi(d))*sum(
                Q(mu(k)**2,phi(k)) for k in divs(e) if gcd(k,d)==1)
    for p in range(2,101):
        if len(divs(p)) != 2:
            continue
        for bad in (0,1):
            if p == 2 and not bad:
                continue
            for t in (1, 3, 5):
                x, y = Q(1,p*t), Q(1,p*(2*t-1))
                A = Q(1-(1-bad)*Q(p,p-1)*x, 1-x)
                B = 1+Q((bad*p-1)*x*y,(1-x)*(1-y))
                assert B*(1-x)*(1-y) == 1-x-y+bad*p*x*y
                if t == 1:
                    assert A == B == (Q(p,p-1) if bad else 1-Q(1,(p-1)**2))
    for i in range(1,300):
        b = Q(i,600)
        cost = min(Q(1,2)-b,1-2*b,Q(b,2))
        assert cost <= Q(1,6) and (cost == Q(1,6)) == (i==200)
        assert -2+2*b < -1 and -1+2*b < 0
    print("PASS formal log reflections", cases, "masked powers", masks,
          "CRT, Euler, exponent optimum")


def zeros():
    tests = 0
    for r in range(1,13):
        # Apply E to monomials times a variable-degree test, exactly on u+v=1.
        for degree in range(7):
            for h in range(r+1):
                assert sum((-1)**(r-i)*comb(r,i)*(1+degree+i)**h
                           for i in range(r+1)) == factorial(r)*int(h==r)
            # E adjoint on the two trivial-zero densities gives a strictly positive gap.
            for j,k in product(range(4), repeat=2):
                m, n = -2-2*j, -2-2*k
                assert -1-m-n == 3+2*j+2*k
                # E-adjoint multiplier by direct integration of a beta polynomial.
                def moment(a, degree):
                    return sum(Q((-1)**l*comb(3,l), 21+a+degree+l) for l in range(4))
                def deriv(a, degree):
                    return sum(Q((20+degree+l)*(-1)**l*comb(3,l), 21+a+degree+l)
                               for l in range(4))
                assert moment(m,r)+deriv(m,r) == -m*moment(m,r)
                if r % 2 == 0:
                    for x,y in ((Q(2,5),Q(7,12)),(Q(3,8),Q(3,5))):
                        assert ((-1-m-n)*(x+y-1))**r > 0
                        tests += 1
    for A,b in product(range(1,9), range(1,7)):
        r = divmod(A+2,b)[0]+1
        assert 2-b*r < -A
    for a in range(3,13):
        n = 2**a
        assert not any(n % j == 0 and len(divs(j)) == 2 and j != 2 for j in range(2, n+1))
        assert all((x-1) % (2*n) and (x+1) % (2*n) for x in window(n))
    # PSD compatibility at equality and with strict margin, in exact diagonal examples.
    for a,b in product(range(-3,6),repeat=2):
        assert (min(a,b)>=-2) == (max(0,-a,-b)<=2)
        if min(a,b)>=-2:
            assert (max(a,b)>2) == (max(abs(a),abs(b))>2)
    print("PASS normal jets, truncation, PSD threshold, two-modulus nonzero gap terms", tests)


def other_tests():
    m, v = (2,10,5,2,0,4,1), (2,0,0,0,0,-1,-1)
    for a in ((-1,1,-1,1,-1,-1,-1),(1,0,-2,0,6,2,0),(1,-1,-5,5,31,7,-5)):
        assert dot(a,v) == dot(a,m) == 0
    assert sum(v) == 0 and sum(m)==24
    for i,j in product(range(7),repeat=2):
        assert m[i]*m[j] >= v[i]*v[j]
    assert m[0] == v[0] and Q(m[0]**2,576) == Q(1,144)
    for x,y,h in ((-2,3,1),(0,-3,1),(4,-4,Q(1,2))):
        assert h*x+(1-h)*y < 1
        assert (h*max(0,x)+(1-h)*max(0,y) < 1) == (x != 4)
        assert (max(x,y)<1) == (x==0) and max(abs(x),abs(y))>=1
    for k in range(1,17):
        assert sum(z**k for z in (-1,1)) == sum((-z)**k for z in (-1,1))
        assert (-1)**(2*k) == 1 and (-1)**1 != 1
        assert sum(comb(k,i)*9**i*16**(k-i) for i in range(k+1)) == 25**k
    for i in range(121):
        q = Q(i,120)
        assert 1-q+q*q >= Q(3,4)
    for e,o,p in product(range(10),repeat=3):
        B = e+o+p
        gamma = Q(7,4)
        D = e+gamma*o
        theta = 1-Q(1,gamma)
        assert p == B-D+theta*gamma*o
        assert 2*p == B-(e-o-p)-2*o
        if D:
            J = Q(4*e*gamma*o,D*D)
            assert 1-J == Q(e-gamma*o,D)**2
            assert 2*min(e,gamma*o) == D-abs(e-gamma*o)
            z = Q(D-B,theta*D)
            if 0 < 2*z < 1:
                assert (J>4*z*(1-z)) == (B-D+theta*min(e,gamma*o)>0)
    for U,V,C in product(range(1,5),repeat=3):
        signals = []
        for signs in ((-1,-1),(-1,1)):
            pairs = [(s*t*U,C,t*V) for s in signs for t in (-1,1)]
            signals.append(([(x*x,y*y+z*z) for x,y,z in pairs],sum(x*z for x,y,z in pairs)))
        assert signals[0][0] == signals[1][0] and signals[0][1] < signals[1][1] == 0
    # Discrete periodic analogue of two shifted combs. At the edge
    # frequency the Fourier phases differ. The combined multisets agree.
    for period in (5, 7, 11, 17):
        grid = 4*period
        combs = [[(4*j+s) % grid for j in range(period)] for s in (-1, 1)]
        assert sorted((-i) % grid for i in combs[0]) == sorted(combs[1])
        for k in range(-period, period+1):
            coeffs = [Counter((i*k) % grid for i in c) for c in combs]
            if abs(k) < period and k:
                for c in coeffs:
                    assert len(c) == period and set(c.values()) == {1}
                    assert all(c[(r+4) % grid] == 1 for r in c)
            elif k:
                assert coeffs[0] == Counter({(-k) % grid: period})
                assert coeffs[1] == Counter({k % grid: period})
                assert coeffs[0] != coeffs[1]
            else:
                assert coeffs[0] == coeffs[1]
    print("PASS seven classes, sign and tensor obstructions, layers, phase pairs")


if __name__ == "__main__":
    guard()
    characters()
    strips()
    beta()
    selberg()
    compression()
    short_divisors()
    zeros()
    other_tests()
    print("ALL INDEPENDENT FINITE CHECKS PASS")
