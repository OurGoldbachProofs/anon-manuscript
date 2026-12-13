"""Finite regression checks for Gaussian two-point correlations.

Run with ordinary CPython (no -O). Ring calculations are integral. Quadrature,
scale margins and displayed decimal rates are floating-point diagnostics.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import (cos, sin, log, sqrt, pi, prod, isqrt, floor, exp, gcd)

ONE = (1, 0)
ZERO = (0, 0)

if not __debug__:
    raise RuntimeError("verification requires assertions enabled")


def norm(z):
    return z[0]**2 + z[1]**2


def mul(z, w):
    a, b = z
    c, d = w
    return a*c-b*d, a*d+b*c


def add(z, w):
    return z[0]+w[0], z[1]+w[1]


def sub(z, w):
    return z[0]-w[0], z[1]-w[1]


def residue(z, p):
    a, b = mul(z, (p[0], -p[1]))
    return a % norm(p), b % norm(p)


def divides(p, z):
    return residue(z, p) == ZERO


def edge_checks():
    # Normalizing the product again changes its direction by a unit.
    assert mul((2, 1), (1, 2)) == (0, 5)
    # Modulo (1+i)^2 the two zero classes are distinct.
    square = mul((1, 1), (1, 1))
    sites = list(product(range(2), repeat=2))
    assert len({residue(z, square) for z in sites}) == 4
    assert sum(divides(square, z) or divides(square, add(z, ONE))
               for z in sites) == 2
    # A mixed difference need not vanish after imposing a site test.
    p = (2, 1)
    rs = [(a, 0) for a in range(5)]
    assert len({residue(z, p) for z in rs}) == 5
    indicator = [int(divides(p, z)) for z in rs]
    assert sum((5*h-1)*(1-h) for h in indicator) == -4
    # Two columns, no padding. The persistent label p lasts to the end.
    # This length-three word is forbidden in both directions. The prefix
    # before the last departure vanishes modulo z, so use the middle label.
    x, middle, z = (1, 1), (1, 2), (2, 3)
    steps = [mul(p, label) for label in (x, middle, z)]
    a, b, c = steps
    assert divides(x, add(b, c)) and divides(z, add(a, b))
    assert not divides(z, b) and not divides(middle, a)
    assert all(not divides(label, step) for label, step in ((x, c), (z, a)))
    # Produce a common positive origin by solving the middle congruence.
    for j in range(norm(middle)):
        origin = mul(mul(a, z), (j, 0))
        if divides(middle, add(origin, a)):
            break
    else:
        raise AssertionError("missing CRT solution")
    for step in steps:
        assert divides(step, origin)
        origin = add(origin, step)
        assert divides(step, origin)
    # Test both directed components with complex phases, including reversal.
    U = [[0, 1+2j, 0], [0, 0, -3j], [2-1j, 0, 0]]
    for a, b in product(range(3), repeat=2):
        x, y = U[a][b], U[b][a].conjugate()
        plus, minus = x+y, 1j*(x-y)
        assert (plus-1j*minus)/2 == x
        assert (plus+1j*minus)/2 == y
    # Deterministic environment on Z[i]/(1+i). A path may revisit a site.
    # With L=K=1 the full divisor sum gives equality for every suffix.
    q = (1, 1)
    for directions in product((-1, 1), repeat=4):
        def suffix(z, j):
            if j == len(directions):
                return F(1)
            choices = [(ONE, 1), (q, 4)] if divides(q, z) else [(ONE, 1)]
            w = sum(u for _, u in choices)
            return sum(F(u, w)*suffix(add(z, mul(mul(d, p), (directions[j], 0))), j+1)
                       for d, u in choices)
        assert suffix(ZERO, 0) == suffix(ONE, 0) == 1


def rank(rows):
    # Fraction-free elimination in Q(i)
    rows = list(rows)
    r = 0
    while rows:
        pivot = rows.pop()
        if any(x != ZERO for x in pivot):
            j = next(i for i, x in enumerate(pivot) if x != ZERO)
            rows = [[sub(mul(pivot[j], x), mul(row[j], y))
                     for x, y in zip(row, pivot)] for row in rows]
            r += 1
    return r


def forest(word, offsets, k, primes):
    # All-lit one-column case. Quotient by maximal independent pairs.
    unit = {p: [ONE if p == z else ZERO for z in primes] for p in primes}
    v = [ZERO]*len(primes)
    starts = defaultdict(list)
    span = []
    for p, t in word:
        for old in starts[p]:
            trial = span+[unit[p], list(map(sub, v, old))]
            if rank(trial) == len(trial):
                span = trial
        starts[p].append(v)
        v = [add(a, mul(t, b)) for a, b in zip(v, unit[p])]
    basis = span[:]
    regular = set()
    for p in primes:
        if rank(basis+[unit[p]]) > len(basis):
            regular.add(p)
            basis.append(unit[p])
    # One occurrence per half after excluding returns. Transition point IDs
    # are computed by exact quotient equality, not by actual lattice equality.
    points, edges = [], set()
    for lo in (0, k):
        if len(set(p for p, _ in word[lo:lo+k])) != k:
            return len(span)//2, False
        for i in range(lo+1, lo+k):
            p, q = word[i-1][0], word[i][0]
            if {p, q} <= regular:
                for j, old in enumerate(points):
                    if rank(span+[list(map(sub, offsets[i], old))]) == len(span):
                        break
                else:
                    j = len(points)
                    points.append(offsets[i])
                edges.update([(p, j), (q, j)])
    comp = {x: x for x in list(regular)+list(range(len(points)))}
    for x, y in sorted(edges):
        a, b = comp[x], comp[y]
        assert a != b
        comp = {z: a if c == b else c for z, c in comp.items()}
    return len(span)//2, True


def walks():
    primes = [(2, 1), (1, 2), (3, 2)]
    pad, shift = (1, 1), (1, 4)
    moduli = primes+[pad]
    # The tuples of all independent residues form one CRT period.
    period = prod(map(norm, moduli))
    reps = {}
    for z in product(range(130), repeat=2):
        reps[tuple(residue(z, p) for p in moduli)] = z
    assert len(reps) == period
    alphabet = [(p, mul(shift, (s*q[0], s*q[1]))) for p, q, s in
                product(primes, [ONE, pad], [1, -1])]
    for k in (2, 3):
        halves = defaultdict(list)
        for half in product(alphabet, repeat=k):
            if any(a[0] == b[0] for a, b in zip(half, half[1:])):
                continue
            v = ZERO
            for p, t in half:
                v = add(v, mul(p, t))
            halves[v].append(half)
        tally = Counter()
        for same_end in halves.values():
            for left, right in product(same_end, repeat=2):
                if left[-1][0] != right[-1][0]:
                    continue
                word = left + tuple((p, sub(ZERO, t)) for p, t in reversed(right))
                tally['closed'] += 1
                v, f, offsets = ZERO, [ZERO]*len(primes), []
                constraints = defaultdict(list)
                for p, t in word:
                    offsets.append(f[:])
                    f[primes.index(p)] = add(f[primes.index(p)], t)
                    constraints[p].append(v)
                    if divides(pad, t):
                        constraints[pad].append(v)
                    v = add(v, mul(p, t))
                assert v == ZERO
                ok = all(len({residue(a, p) for a in xs}) == 1
                         for p, xs in constraints.items())
                # Sum the full signed numerator with each factor scaled by Np.
                def local(p, z):
                    if p == pad:
                        return int(all(divides(p, add(z, a)) for a in constraints.get(p, ())))
                    return prod(norm(p)*divides(p, add(z, a))-1 for a in constraints.get(p, ()))
                lookups = {}
                for p in moduli:
                    tab = {}
                    for z in reps.values():
                        r = residue(z, p)
                        if r not in tab:
                            tab[r] = local(p, z)
                        if len(tab) == norm(p):
                            break
                    lookups[p] = tab
                direct = sum(prod(lookups[p][r] for p, r in zip(moduli, rs)) for rs in reps)
                assert direct == prod(sum(tab.values()) for tab in lookups.values())
                lit = sum(all(divides(p, add(z, a)) for p, xs in constraints.items()
                              for a in xs) for z in reps.values())
                assert lit == (period//prod(map(norm, constraints)) if ok else 0)
                if any(len(constraints[p]) == 1 for p in primes):
                    assert direct == 0
                    tally['singleton'] += 1
                if ok:
                    tally['lit'] += 1
                    r, valid = forest(word, offsets, k, primes)
                    tally['rank'+str(r)] += 1
                    tally['forest'] += valid
        assert tally['forest'] and tally['closed'] >= tally['lit'] > 0
        print('walk length', 2*k, 'CRT period', period, sorted(tally.items()))
    # Independent harmonic sampling, two controls and a nonsingular minor.
    ps = [(a, b) for a in range(1, 11) for b in range(1, 11)
          if 13 <= (n := a*a+b*b) <= 101 and all(n % d for d in range(2, isqrt(n)+1))]
    B = [[(1, 1), ONE], [ONE, (2, 1)]]
    assert rank(B) == 2
    mass = sum(F(1, norm(p)) for p in ps)
    weights = [1/norm(p)/float(mass) for p in ps]
    prob = 0.
    for x, wx in zip(ps, weights):
        for y, wy in zip(ps, weights):
            targets = [add(mul(a, x), mul(b, y)) for a, b in B]
            prob += wx*wy*prod(sum(w for p, w in zip(ps, weights) if divides(p, h))
                               for h in targets)
    maxnorm = (2*sqrt(101)*(1+sqrt(5)))**2
    bound = max(weights)*(1+floor(log(maxnorm, 13)))
    assert 0 < prob <= bound < 1
    print('rank-2 probability %.9f upper %.9f' % (prob, bound))


def padding():
    # Exact enumeration of the two-divisor law, including ties and inert ideals.
    def test(P, L, width, label):
        assert all(p % 5 != 1 and log(p) <= L for p in P)
        total = collision = near = S = S2 = F(0)
        for bits in product((0, 1), repeat=len(P)):
            alive = [p for p, b in zip(P, bits) if b]
            prob = prod(F(1 if b else p-1, p) for p, b in zip(P, bits))
            bins, divisors = Counter(), []
            for select in product((0, 1), repeat=len(alive)):
                q = prod(p for p, b in zip(alive, select) if b)
                u = 4**sum(select)
                divisors.append((q, u))
                bins[floor((log(q)+.17)/width)] += u
            w = 5**len(alive)
            assert sum(bins.values()) == w
            total += prob
            S += prob*w
            S2 += prob*w*w
            collision += prob*sum(x*x for x in bins.values())/w
            near += prob*sum(u*v for a, u in divisors for b, v in divisors
                             if abs(log(a)-log(b)) <= 1)/w
        assert total == 1 and S == prod(F(p+4, p) for p in P)
        assert S2 == prod(F(p+24, p) for p in P)
        assert collision <= near <= S
        print(label, len(P), 'Ew=%.7g Ew2=%.7g collision=%.8f near=%.8f' %
              (S, S2, collision/S, near/S))
    test([5, 5, 9, 13, 13, 17, 17], 3, .5, 'scaled lower cut 3')
    # Actual large cutoff, sparse subfamily via Lucas-Lehmer for inert primes.
    L = 5000
    P = []
    for r in [1279, 2203]:
        p = (1 << r)-1
        x = 4
        for _ in range(r-2):
            x = (x*x-2) % p
        assert x == 0 and p % 4 == 3 and p*p > L**100
        P.append(p*p)
    test(P, L, .5, 'literal cutoff sparse subset (no full-law inference)')
    # Whole supplies in smaller windows; deterministic quadrature with Lipschitz error.
    for L in (6, 9, 12):
        top = floor(exp(L))
        sieve = bytearray([1])*(top+1)
        P = []
        for p in range(2, top+1):
            if not sieve[p]:
                continue
            for j in range(p*p, top+1, p):
                sieve[j] = 0
            if p % 4 == 1:
                P.extend([p, p])
            elif p % 4 == 3 and p*p <= top:
                P.append(p*p)
        P = [p for p in P if p > L**2 and p % 5 != 1]
        blocks = [(log(p), 8/(5*(p+4)), n) for p, n in Counter(P).items()]
        steps = 512
        area = 4/steps*sum(prod((1-c*(1-cos((2*j+1)*x/steps)))**n
                                for x, c, n in blocks) for j in range(steps))
        err = 2/steps*sum(x*c*n for x, c, n in blocks)
        assert 0 < area <= 4 and err < .1
        # Independently bound the midpoint remainder via the second derivative.
        # Each of the factors has absolute value at most one.
        second = sum(x*x*c*n for x, c, n in blocks) + sum(
            x*c*n for x, c, n in blocks)**2
        assert 4*(2/steps)**2*second/24 < err-1e-7
        print('whole scaled L^2 window L=%d ideals=%d integral=%.7f err<=%.7f' %
              (L, len(P), area, err+1e-8))
    # Continuum majorant, split at 1/(100 log L), integrate its two bounds.
    for L in (10**4, 10**12, 10**24, 10**48):
        b = 100*log(L)
        assert b < L
        print('majorant L=%.0e L*small=%.7f L*large=%.7f' %
              (L, 10*(1-(1+L/b)**(-.2)), 2*L*(2-1/b)*(b/L)**1.2))


def geometry():
    worst = 0
    for j in range(97):
        c, s = cos(2*pi*j/97), sin(2*pi*j/97)
        x, y = .23*c-.37*s, .23*s+.37*c
        assert abs(c*c+s*s-1) < 1e-14
        # Perimeter bound for translating a rotated unit square
        u, v = x*c+y*s, -x*s+y*c
        area = 2*(1-(1-abs(u))*(1-abs(v)))
        assert abs(area-2*(1-.77*.63)) < 1e-14 and area <= 4*sqrt(x*x+y*y)
    for R in [81, 256, 625]:
        for p in [(1, 1), (2, 1), (1, 2), (3, 0), (3, 2), (4, 3)]:
            d = norm(p)
            if d*d > R:
                continue
            counts = Counter(residue((a, b), p) for a in range(-R, R+1)
                             for b in range(-isqrt(R*R-a*a), isqrt(R*R-a*a)+1))
            assert len(counts) == d
            main = pi*R*R/d
            error = max(abs(n-main) for n in counts.values())
            assert error <= pi*(sqrt(2)*R/sqrt(d)+.5)
            worst = max(worst, error/main)
    print('97 rotations; disk all-coset maximum relative error %.8f' % worst)


def hecke():
    # U=log log X. Logs of scales, without exponentiating X. Width up to c_K.
    for U in (80, 200, 800):
        for a, h in ((.75, .02), (.91, .14)):
            loglogV = U+log(3)  # V <= X^2+H+1
            logden = max(log(4*U+log(2)), (2*loglogV+log(loglogV))/3)
            slack = (a-h)*U-logden
            assert slack > 0 and 10*exp(h*U) < exp(.5*U)
            print('Coleman U=%d (a,h)=(%.2f,%.2f) log width margin=%.5f' %
                  (U, a, h, slack))
        for j in range(501):
            t = pi*U**(-.4)+(pi-pi*U**(-.4))*j/500
            assert 1-max(0, cos(t)) >= t*t/pi**2-1e-14


def eps():
    # At inert primes the rational norm exponent is twice the ideal exponent.
    R = 1000
    m = (R+1)**2
    spf = list(range(m+1))
    for p in range(2, isqrt(m)+1):
        if spf[p] == p:
            for n in range(p*p, m+1, p):
                if spf[n] == n:
                    spf[n] = p
    twice = bytearray(m+1)
    sq = bytearray([1])*(m+1)
    for n in range(2, m+1):
        p = spf[n]
        twice[n] = twice[n//p]+(1 if p % 4 == 3 else 2)
        sq[n] = int(sq[n//p] and (n//p) % p != 0)
    def squarefree(a, b, n):
        # An inert divisor of gcd(a,b) is allowed once, as is a split pair.
        g = gcd(a, b)
        if not sq[g] or g % 2 == 0:
            return False
        h = n//(g*g)
        return sq[h] and gcd(h, g) == 1
    for r in (30, 100, 300, 1000):
        X = r*r
        patterns, mob = [0]*4, [0]*4
        equal = 0
        for a in range(-r, r+1):
            for b in range(isqrt(X-a*a)+1):
                n, t = a*a+b*b, (a+1)**2+b*b
                if not n*t:
                    continue
                weight = 1+(b != 0)
                assert (twice[n] | twice[t]) % 2 == 0
                index = 2*((twice[n]//2) % 2)+(twice[t]//2) % 2
                patterns[index] += weight
                equal += weight*(twice[n] == twice[t])
                if squarefree(a, b, n) and squarefree(a+1, b, t):
                    mob[index] += weight
        total = sum(patterns)
        assert total == 2*r+1+2*sum(isqrt(X-a*a) for a in range(-r, r+1))-2
        print('X=%d n=%d EPS=%d %.7f leading=%.7f' %
              (X, total, equal, equal/total, 1/(2*sqrt(pi*log(log(X))))))
        print(' (++,+-,-+,--) lambda', patterns, 'mu', mob, 'mu support=%.7f' % (sum(mob)/total))


if __name__ == '__main__':
    edge_checks()
    walks()
    padding()
    geometry()
    hecke()
    eps()
