"""Finite identities and inequalities. Run in isolated mode with assertions."""

def part_2():
    print("Part 2")
    import ast
    import sys
    from collections import Counter, defaultdict
    from fractions import Fraction as Q
    from functools import lru_cache
    from itertools import product
    from math import gcd, lcm, prod
    from pathlib import Path


    def quotient(n, d):
        q, r = divmod(n, d)
        assert r == 0
        return q


    @lru_cache(None)
    def factors(n):
        assert n >= 1
        ans = []
        p = 2
        while p * p <= n:
            a = 0
            while n % p == 0:
                n = quotient(n, p)
                a += 1
            if a:
                ans.append((p, a))
            p += 1
        if n > 1:
            ans.append((n, 1))
        return tuple(ans)


    @lru_cache(None)
    def divisors(n):
        return tuple(sorted(prod(t) for t in product(*[
            [p ** j for j in range(a + 1)] for p, a in factors(n)])))


    def phi(n):
        return prod((p - 1) * p ** (a - 1) for p, a in factors(n))


    def mobius(n):
        return 0 if any(a > 1 for p, a in factors(n)) else (-1) ** len(factors(n))


    def prim(n):
        return sum(mobius(quotient(n, d)) * phi(d) for d in divisors(n))


    def imbalance(n):
        return sum(mobius(quotient(n, d)) * phi(d) for d in divisors(gcd(n, 2)))


    def oddprim(n):
        return quotient(prim(n) - imbalance(n), 2)


    def unit_list(n):
        return [j for j in range(n) if gcd(j, n) == 1]


    # Base ring for formal local identities is Q[X]. Coefficients in ascending order.
    def plus(*args):
        out = [0] * max(map(len, args))
        for a in args:
            for i, v in enumerate(a):
                out[i] += v
        while len(out) > 1 and not out[-1]:
            out.pop()
        return tuple(out)


    def times(*args):
        r = (1,)
        for a in args:
            out = [0] * (len(a) + len(r) - 1)
            for i, x in enumerate(a):
                for j, y in enumerate(r):
                    out[i + j] += x * y
            r = plus(out)
        return r


    def mono(k, c=1):
        return (0,) * k + (c,)


    def local_checks():
        for p in (2, 3, 5, 7, 11):
            r = Q(1, p)
            b = Q(p, p - 1)
            f = (b * b * (1 - 2 * r), b * b * r)
            assert times((1, -r), f) == plus((1,), times((-Q(1, (p - 1)**2),), (1, -1), (1, -1)))
            if p == 2:
                assert f == (0, 2)
            else:
                assert f == times((1 - Q(1, (p - 1)**2),), (1, Q(1, p - 2)))
            # X^j times the ramified factor. No inversion of a variable required.
            for a in range(1, 7):
                gj = [f] + [times(mono(j - 1), (-r * b * b, b * b)) for j in range(1, a + 1)]
                full = plus(*(times((prim(p**j),), g) for j, g in enumerate(gj)))
                skew = plus(*(times((imbalance(p**j),), g) for j, g in enumerate(gj)))
                assert full == mono(a, phi(p**a) * b)
                expected = (b, -b) if p > 2 else ((0, 2) if a == 1 else (0, 4, -4))
                assert skew == expected
                assert plus(full, times((-1,), skew)) == plus(*(
                    times((2 * oddprim(p**j),), g) for j, g in enumerate(gj)))
                for v in range(8):
                    # Ramanujan projector without dividing by the p=2 zero density.
                    density = b if v else (1 - 2 * r) * b * b
                    ans = density
                    for j in range(1, a + 1):
                        q = p**j
                        cq = sum(d * mobius(quotient(q, d)) for d in divisors(gcd(q, p**v)))
                        ans += prim(q) * Q(q * cq, phi(q)**2)
                    assert ans == phi(p**a) * density * int(v >= a)
            # Rational arguments away from poles. Unswapped, swapped and removed ratios.
            for x in (Q(2, 3), Q(4, 5), Q(1), Q(7, 6)):
                c, d = r, x
                a, b0 = c + Q(1, 13), d - Q(1, 17)

                def zlocal(u, v):
                    return (1 - u*d - v*c + c*d) * (1 - u*v)**(-1)

                assert zlocal(a, b0) == 1 + (a-c)*(b0-d)*(1-a*b0)**(-1)
                assert zlocal(r * d**(-1), r * c**(-1)) == (1-2*r+r*x)*(1-r*x**(-1))**(-1)
                assert c*d*(1-c*d)**(-2) - (c*d)**2*(1-c*d)**(-2) == x * (p-x)**(-1)
                for y in (Q(3, 2), Q(-1), Q(2, 5)):
                    def ratio(u, v):
                        return (1-c*y)*(1-d*y**(-1))*((1-u*y)*(1-v*y**(-1)))**(-1)
                    removal = (1-a*y)*(1-b0*y**(-1))*((1-c*y)*(1-d*y**(-1)))**(-1)
                    assert ratio(a, b0)*removal == 1
                    assert ratio(c, d) == 1
            print('Euler Q[X] and rational identities', p, 'exponents 1..6 OK')


    def monic_reduce(f, g, exact=False):
        assert g[-1] == 1
        a = list(f)
        q = [0] * max(0, len(f) - len(g) + 1)
        for j in reversed(range(len(q))):
            c = a[j+len(g)-1]
            q[j] = c
            for k, v in enumerate(g):
                a[j+k] -= c*v
        if exact:
            assert not any(a)
            return tuple(q)
        return tuple(a[:len(g)-1])


    @lru_cache(None)
    def cyclo(n):
        v = (-1,) + (0,)*(n-1) + (1,)
        for d in divisors(n):
            if d < n:
                v = monic_reduce(v, cyclo(d), True)
        assert len(v) == phi(n) + 1
        return v


    def root_sum(order, powers):
        f = [0] * order
        for power in powers:
            f[power % order] += 1
        coeff = monic_reduce(f, cyclo(order))
        assert not any(coeff[1:])
        return coeff[0]


    def local_dual(p, a):
        n = p ** a
        size = phi(n)
        if p == 2 and a >= 3:
            axes = [(n - 1, 2), (5, quotient(size, 2))]
        else:
            g = next(g for g in unit_list(n) if len({pow(g, j, n) for j in range(size)}) == size)
            axes = [(g, size)]
        coords = tuple(product(*(range(b) for g, b in axes)))
        table = {prod(pow(g, j, n) for j, (g, b) in zip(x, axes)) % n: x for x in coords}
        assert sorted(table) == unit_list(n)
        order = lcm(*(b for g, b in axes))
        rows = []
        for k in coords:
            char = {u: sum(ki*xi*quotient(order, b) for ki, xi, (g, b) in zip(k, x, axes)) % order
                    for u, x in table.items()}
            conductor = next(p**j for j in range(a+1)
                             if all(e == 0 for u, e in char.items() if (u-1) % (p**j) == 0))
            rows.append((conductor, char))
        return n, order, rows


    @lru_cache(None)
    def family(n):
        parts = [local_dual(p, a) for p, a in factors(n)]
        order = lcm(*(b for m, b, rows in parts))
        units = unit_list(n)
        out = []
        for pack in product(*(rows for m, b, rows in parts)):
            d = prod(h for h, table in pack)
            row = {}
            for u in units:
                val = sum(quotient(order, b)*table[u % m]
                          for (h, table), (m, b, rows) in zip(pack, parts)) % order
                assert row.setdefault(u % d, val) == val
            assert len(row) == phi(d)
            parity = row[(-1) % d]
            assert (2*parity) % order == 0
            out.append((d, int(parity != 0), row))
        assert len(out) == phi(n)
        assert len({(d, tuple(sorted(r.items()))) for d, e, r in out}) == phi(n)
        return order, out


    def selector(n, a, b):
        if gcd(n, a*b) != 1:
            return 0
        return int((a-b) % n == 0) - int((a+b) % n == 0)


    def conductor_sum(n, by_d, size):
        # Independent specialization of each X_p. Strip out all common factors.
        for j in (0, 1, 3):
            x = {p: Q(p+1, p+1+j) for p, a in factors(n)}
            def value(d):
                z = Q(1)
                for p, e in factors(n):
                    r = Q(1, p)
                    if d % p:
                        z *= (1 - 2*r + r*x[p])*(1-r)**(-2)
                    else:
                        b = dict(factors(d))[p]
                        z *= x[p]**b * (1 - r*x[p]**(-1)) * (1-r)**(-2)
                return z
            observed = sum(Q(by_d[d], size)*value(d) for d in divisors(n))
            target = prod(x[p]**e * Q(p,p-1) for p,e in factors(n))
            signed = 2*x[2] if n % 4 else 4*x[2]*(1-x[2])
            signed *= prod((1-x[p])*Q(p,p-1) for p in x if p > 2)
            assert observed == target - Q(1, phi(n))*signed
            if j == 0:
                assert observed == target
            else:
                assert observed < target
        # Linear coefficients of the logarithmic effective conductor, one prime at a time.
        for p, a in factors(n):
            ex = sum(m * dict(factors(d)).get(p, 0) for d,m in by_d.items())
            skew = 2 if p == 2 and len(factors(n)) == 1 else int(p > 2 and n == 2*p**a)
            assert Q(ex, size) == a - Q(1, p-1) + Q(skew, phi(n))


    def check_modulus(n):
        order, family_rows = family(n)
        odd = [(d, row) for d, e, row in family_rows if e]
        size = quotient(phi(n), 2)
        assert len(odd) == size
        by_d = Counter(d for d, row in odd)
        blocks = defaultdict(list)
        for d, row in odd:
            blocks[d].append(row)
        all_d = Counter(d for d, e, row in family_rows)
        for d in divisors(n):
            assert all_d[d] == prim(d) and by_d[d] == oddprim(d)
        conductor_sum(n, by_d, size)
        for u in unit_list(n):
            x = root_sum(order, (row[u % d] for d, row in odd))
            assert x == size*selector(n, u, 1)
        # Verify the primitive odd kernel at every unit ratio, including units
        # of the smaller conductor that need not be units of the whole modulus.
        for d, rows in blocks.items():
            coeff = [(j, mobius(quotient(d, j))*phi(j)) for j in divisors(d)]
            for u in unit_list(d):
                actual = root_sum(order, (row[u] for row in rows))
                expected_twice = sum(c*selector(j, u, 1) for j, c in coeff)
                assert 2*actual == expected_twice
        # Each ordered prime-power pair is a distinct formal coefficient.
        powers = [j for j in range(2, 43) if len(factors(j)) == 1]
        def moment(a, b):
            return root_sum(order, (row[a % d]-row[b % d] for d, row in odd if gcd(a*b, d) == 1))
        count = [0] * 4
        for a, b in product(powers, repeat=2):
            aa, bb = (int(gcd(v, n) > 1) for v in (a, b))
            gg = moment(a, b)
            ge, eg, ee = -bb*gg, -aa*gg, aa*bb*gg
            assert gg + ge + eg + ee == size * selector(n, a, b)
            for j, z in enumerate((gg, ge, eg, ee)):
                count[j] += int(z != 0)
            if aa or bb:
                skip = {factors(v)[0][0] for v in (a, b) if gcd(v, n) > 1}
                t = prod(p**j for p, j in factors(n) if p not in skip)
                if aa and bb:
                    assert ee == quotient(phi(t) * selector(t, a, b), 2)
                if aa != bb:
                    assert gg == quotient(phi(t) * selector(t, a, b), 2)
            if a == b:
                assert gg == sum(by_d[d] for d in divisors(n) if gcd(a, d) == 1)
                if aa:
                    assert ee == (quotient(phi(t), 2) if t > 2 else 0)
        if n == 6:
            assert all(count)
        print('N', n, 'odd', sorted(by_d.items()), 'nonzero [gg,gE,Eg,EE]', count)
        return count


    def check_two(n):
        order, chars = family(2*n)
        m = quotient(phi(n), 2)
        parts = {sign: [(d, row) for d, e, row in chars if e and (row[(1+n) % d] != 0) == sign]
                 for sign in (False, True)}
        for sign, rows in parts.items():
            assert len(rows) == m
            for d, row in rows:
                assert (n % d != 0) == sign
        e = dict(factors(n))[2]
        gap = sum(dict(factors(d)).get(2, 0) for d,row in parts[True])
        gap -= sum(dict(factors(d)).get(2, 0) for d,row in parts[False])
        parity_correction = 2 if len(factors(n)) == 1 else 0
        assert gap == 2*m - quotient(parity_correction, 2)
        assert all(dict(factors(d))[2] == e+1 for d,row in parts[True])
        coeffs = {2: Q(gap, m)}
        for p, power in factors(n):
            if p == 2:
                continue
            plus_sum = sum(dict(factors(d)).get(p, 0) for d,row in parts[True])
            minus_sum = sum(dict(factors(d)).get(p, 0) for d,row in parts[False])
            coeffs[p] = Q(plus_sum-minus_sum, m)
            assert coeffs[p] == (-Q(1, m) if n == 2*p**power else 0)
        if n in (8, 10, 18, 30):
            print('two-conductor mean log gap by prime', n, sorted(coeffs.items()))
        units = [a for a in range(n) if gcd(a, n) == 1 and n < 3*a < 2*n]
        def val(sign, a, b):
            return root_sum(order, (r[a % d]-r[b % d] for d, r in parts[sign]))
        for a, b in product(units, repeat=2):
            assert val(False, a, b) == m*(int(a == b)-int(a+b == n))
            assert val(True, a, b) == m*(int(a == b)+int(a+b == n))
        return len(units)**2


    def adversaries():
        def pairs(n):
            def sel(a):
                return len(factors(a)) == 1 and sum(j for p, j in factors(n-a)) % 2 == 0
            return [(a, n-a) for a in range(1, n)
                    if n < 3*a < 2*n and gcd(a,n) == 1 and sel(a) and sel(n-a)]
        assert pairs(74) == [(25,49), (49,25)]
        # Nonnegative semiprime preimage with one survivor per reflected orbit.
        n = 4096
        w = {a for a in unit_list(n) if len(factors(a)) == 2 and all(j == 1 for p,j in factors(a))}
        drop = {a for a in w if a > n-a and n-a in w}
        keep = w - drop
        assert drop and keep and not any(n-a in keep for a in keep)
        print('Selberg 74', pairs(74), 'semiprime mirror demo', n, len(w), len(drop), len(keep))
        # Exact second moments of a rational version of the two-window phase table.
        for signs, target in [((-1,-1), -6), ((-1,1), 0)]:
            rows = [(0, s*e*3, 5, e*2) for s in signs for e in (1,-1)]
            assert sum(a*c+b*d for a,b,c,d in rows) == len(rows)*target
            assert sum(b*c-a*d for a,b,c,d in rows) == 0
            assert {(a*a+b*b,c*c+d*d) for a,b,c,d in rows} == {(9,29)}
        print('two-window rational Gram and orientation checks OK')


    def main():
        if not __debug__:
            raise RuntimeError('assertions required')
        source = Path(__file__).read_text(encoding='utf-8')
        tree = ast.parse(source)
        assert chr(47) not in source
        assert not any(isinstance(node, (ast.Div, ast.FloorDiv)) for node in ast.walk(tree))
        assert not any(isinstance(node, ast.Constant) and type(node.value) not in (int, bytes, str, bool, type(None))
                       for node in ast.walk(tree))
        assert sys.flags.isolated and sys.dont_write_bytecode
        print('isolated source audit: no slash, no division nodes, only exact numeric literals')
        local_checks()
        totals = [0]*4
        for n in (4,6,8,10,12,14,18,20,22,24,30,32,36,50,60,64,72,90,98,120,144,200,210,242,288,450,660,2310):
            totals = [a+b for a,b in zip(totals,check_modulus(n))]
        assert min(totals) > 0
        print('two-conductor ordered entries', sum(check_two(n) for n in (8,10,12,18,30,32,60,72,74,90,144,210)))
        adversaries()
        print('PASS finite identities only')


    if __name__ == '__main__':
        main()


def part_3():
    print("Part 3")
    import ast
    from collections import Counter
    from fractions import Fraction as Rat
    from functools import cache
    from itertools import combinations, permutations
    from math import gcd, isqrt, prod
    from pathlib import Path

    if not __debug__:
        raise RuntimeError("Run with assertions")
    source = Path(__file__).read_text(encoding="utf-8")
    assert chr(47) not in source
    for node in ast.walk(ast.parse(source)):
        assert not isinstance(node, (ast.Div, ast.FloorDiv))
        if isinstance(node, ast.Constant):
            assert type(node.value) in (int, bytes, str, bool, type(None))
        if isinstance(node, (ast.Name, ast.Attribute)):
            assert getattr(node, "id", getattr(node, "attr", "")) not in (
                "fl" + "oat", "complex", "truediv", "__truediv__", "eval", "exec")
    print("AST PASS exact arithmetic, no slash characters, assertions enabled")


    def quot(a, b):
        return divmod(a, b)[0]


    def ceilrat(x):
        return -quot(-x.numerator, x.denominator)


    limit = 1600000
    prime = bytearray([1]) * (limit + 1)
    prime[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p*p::p] = bytes(1 + quot(limit - p*p, p))
    proper = {}
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            t = p*p
            while t <= limit:
                assert t not in proper
                proper[t] = p
                t *= p


    def base(t):
        assert 0 < t <= limit
        return t if prime[t] else proper.get(t, 0)


    @cache
    def blocks(q):
        out = []
        p = 2
        while p*p <= q:
            b = 1
            while q % p == 0:
                q = quot(q, p)
                b *= p
            if b > 1:
                out.append((p, b))
            p += 1
        if q > 1:
            out.append((q, q))
        return tuple(out)


    @cache
    def size(q):
        return prod(b - quot(b, p) for p, b in blocks(q))


    def local_trace(q, t, reflection):
        # Multiplication on each local regular representation. At nonunits
        # only the constant vector survives primitive induction.
        answer = 1
        for p, b in blocks(q):
            if t % p:
                if (reflection*t - 1) % b:
                    return 0
                answer *= b - quot(b, p)
        return answer


    def odd(q, t):
        return Rat(local_trace(q, t, 1) - local_trace(q, t, -1), size(q))


    def delta(r, t):
        return int((t - 1) % r == 0) - int((t + 1) % r == 0)


    def put(v, t, c):
        if c:
            v[t] += c
            if not v[t]:
                del v[t]


    def join(*terms):
        v = Counter()
        for c, row in terms:
            for t, a in row.items():
                put(v, t, c*a)
        return v


    def lam(t):
        return Counter({base(t): 1}) if base(t) else Counter()


    stats = Counter()
    examples = {}


    @cache
    def check(q):
        assert q >= 10 and q % 2 == 0 and 3*q <= 2*limit
        stats["q"] += 1
        if all(b > p for p, b in blocks(q)):
            stats["squarefull"] += 1
        # Coordinate t keeps each h(t:q) log p separate, even on the plateau.
        # -1 is the independent trivial-zero integral.
        a = Counter({-1: -1})
        if q <= 4096:
            ts = range(quot(q, 2)+1, quot(3*q, 2))
        else:
            # For primes in this range all are units and only neighbours survive.
            ts = sorted({q-1, q+1} | {t for t in proper if q < 2*t < 3*q})
        for t in ts:
            if not base(t):
                continue
            stats["samples"] += 1
            put(a, t, -odd(q, t))
        c = Counter()
        for p, b in blocks(q):
            r = quot(q, b)
            if r <= 2:
                for t in (b, b*p, b*p*p):
                    assert odd(q, t) == delta(r, t) == 0
                stats["r" + str(r)] += 1
                if r == 2:
                    assert 2*b == q and 2*b*p >= 3*q
            t = p
            while 2*t < 3*q:
                if 2*t > q:
                    assert t in proper and r != 2
                    value = Rat(delta(r, t), size(b))
                    assert value == odd(q, t)
                    put(c, t, value)
                    if value:
                        key = (p == 2, b > p, value > 0)
                        examples.setdefault(key, (q, t, str(value)))
                        stats["active"] += 1
                t *= p
        d = join((1, a), (1, Counter({-1: 1})), (1, c))
        assert all(9*q <= 10*t <= 11*q for t in d)
        assert d == Counter({t: q-t for t in (q-1, q+1) if base(t)})
        logs = Counter()
        for t, v in d.items():
            put(logs, base(t), v)
        return logs, c, a


    # Independent dense trace on signed pairs of units. Average the permutation
    # over all unit lifts of t at the primes not dividing t.
    dense = 0
    for q in range(10, 257, 2):
        units = [u for u in range(1, q) if gcd(q, u) == 1]
        half = [u for u in units if 2*u < q]
        assert len(units) == size(q) == 2*len(half)
        traces = {u: sum(int(u*v % q == v)-int(u*v % q == q-v) for v in half)
                  for u in units}
        for t in range(quot(q, 2)+1, quot(3*q, 2)):
            if not base(t):
                continue
            r = q
            while gcd(r, t) > 1:
                r = quot(r, gcd(r, t))
            lifts = [traces[u] for u in units if (u-t) % r == 0]
            assert Rat(sum(lifts), len(lifts)*len(half)) == odd(q,t)
            dense += 1
    print("signed permutation traces", dense)

    for q in range(10, 16385, 2):
        check(q)
    for q in (2**19, 2**6*3**4*5**2, 2**2*3**4*7**2, 2*3*5*7*11*13,
              2*3**11, 2**5*quot(2**20-1, 33), 991*992):
        check(q)
    assert check(110)[1][121] == Rat(1, 10)
    assert check(32*quot(2**20-1, 33))[1][2**20] == Rat(1, 16)
    print("identity", sorted(stats.items()))
    print("nonzero examples (p is two, repeated block, positive)", sorted(examples.items()))


    def eps(m):
        assert m >= 11 and gcd(m, 6) == 1
        return 1 if m % 6 == 1 else -1


    hits = Counter()
    for m in range(11, 16384):
        if gcd(m, 6) != 1:
            continue
        e = eps(m)
        d, c, a = check(m+e)
        b = m+2*e
        assert b % 3 == 0 and b > 3
        extra = lam(b)
        remove = lam(m) if m in proper else Counter()
        assert not extra or extra == Counter({3: 1})
        answer = join((e, d), (1, extra), (-1, remove))
        assert answer == (Counter({m: 1}) if prime[m] else Counter())
        hits[bool(extra), bool(remove)] += 1
    assert len(hits) == 4
    print("neighbour and target power masks", sorted(hits.items()))

    # Exact Euler averages, with the two families in one denominator.
    for X in (40, 800, 1200, 2100, 16000, 64000, 330000):
        raw, fix, truth = Counter(), Counter(), Counter()
        rows = Counter()
        corrections = []
        mass = Rat(0)
        for n in range(4, isqrt(3*X-1)+1, 2):
            m = n*n+1
            if m <= 2*X:
                continue
            e = eps(m)
            q = m+e
            assert e == (1 if n % 3 == 0 else -1)
            assert m not in proper and not base(m+2*e)
            rows[e] += 1
            d, c, a = check(q)
            if c:
                corrections.append(n)
            for t, v in a.items():
                if t in (m, m+2*e):
                    put(raw, base(t), e*v)
                else:
                    put(raw, (q, t), e*v)
            put(fix, (q, -1), e)
            for t, v in c.items():
                put(fix, (q, t), e*v)
                mass += abs(v)*base(t).bit_length()
            if prime[m]:
                put(truth, m, 1)
        H = sum(rows.values())
        assert H and join((Rat(1,H), raw), (Rat(1,H), fix)) == join((Rat(1,H), truth))
        print("Euler X, plus, minus, primes, C rows, absolute C mean cap for unit sup",
              X, rows[1], rows[-1], len(truth), corrections, mass*Rat(1,H))

    # Use the exact exponent pair delta=1:4 and xi=1:2. Keep all prime powers.
    counts = Counter()
    for m in range(11, 1001):
        if gcd(6, m) != 1:
            continue
        e = eps(m)
        q = m+e
        values = [y for y in range(2, isqrt(isqrt(m**5))+1) if m**3 < y**4 < m**5]
        bad = [y for y in values if y != m and
               (delta(q,y) or (base(y) and q % base(y) == 0))]
        choices = [p for p in range(isqrt(m)+1, isqrt(4*m)+1) if prime[p]
                   and m*(m*m-1)*q % p and all(y*(y*y-m*m) % p for y in bad)]
        if not choices:
            counts["no small witness"] += 1
            continue
        counts["m"] += 1
        l = choices[0]
        for y in values:
            if not base(y):
                continue
            branch = "old nonunit" if q % base(y) == 0 else (
                "new nonunit" if l == base(y) else "unit")
            counts[branch] += 1
            # Even local trace of the primitive value with conjugate twist.
            u = y*pow(m, -1, l)
            even = Rat(local_trace(l,u,1)+local_trace(l,u,-1), l-1)
            assert odd(q,y)*even == -e*int(y == m)
        assert m % l not in (0, 1, l-1)
    assert all(counts[k] for k in ("unit", "new nonunit", "old nonunit"))
    print("extended modulus", sorted(counts.items()))
    for q in (10, 12, 110, 512):
        probs = [Rat(q+1,q*(j+1)*(j+2)) for j in range(q)]
        assert sum(probs) == 1
        assert all(p > 0 and p*Rat(1,p) == 1 for p in probs)
    print("random band finite probabilities PASS")

    # Different generator, conductor measured by descent on the actual unit group.
    # Evaluate character sums as polynomials modulo the cyclotomic relation.
    def dyadic(n):
        q = 1 << n
        order = q >> 2
        unit = {}
        for v in range(order):
            for sign in (-1, 1):
                u = sign*pow(-3, v, q) % q
                assert u not in unit
                unit[u] = sign, v
        assert len(unit) == q >> 1
        chars = {}
        for j in range(order):
            def phase(u):
                s, v = unit[u]
                return (j*v + (order >> 1)*int(s < 0)) % order
            d = next(d for d in range(2,n+1)
                     if all(phase(u) == 0 for u in range(1,q,1 << d)))
            chars.setdefault(d, []).append(j)
        assert [len(chars[d]) for d in range(2,n+1)] == [1]+[1 << (d-3) for d in range(3,n+1)]
        failures = []
        for t in range((q >> 1)+1, q+(q >> 1), 2):
            sign, v = unit[t % q]
            total = prev = 0
            for d in range(2,n+1):
                poly = Counter()
                for j in chars[d]:
                    flip, k = divmod(j*v % order, order >> 1)
                    put(poly, k, sign*(1-2*flip))
                assert set(poly) <= {0}
                prim = Rat(poly[0],len(chars[d]))
                total += poly[0]
                av = Rat(total, 1 << (d-2))
                assert av == delta(1 << d,t)
                assert prim == (av if d == 2 else 2*av-prev)
                if d >= 3 and abs(t-q) < (1 << (d-1))-1:
                    assert prim == delta(q,t)
                if d >= n-1 and 8*abs(t-q) < q:
                    assert prim == delta(q,t)
                if d == n and base(t) and prim != delta(q,t):
                    failures.append(t)
                prev = av
            assert total == order*delta(q,t)
        assert q-1 not in proper and q+1 not in proper
        low, high = prime[q-1], prime[q+1]
        assert low <= prime[n] and high <= int(n & (n-1) == 0)
        assert not low*high
        d, c, a = check(q)
        assert not c and sum(d.values()) == low-high
        for j in range(1,8):
            assert (low-high)**j == low+(-1)**j*high
        if n == 4:
            assert failures == [9,23]
        print("tower n, odd count, signed hit, wide top mismatch sites", n, order, low-high, failures)


    for n in range(4,12):
        dyadic(n)


    def tuples(left, lo, count):
        if count == 1:
            if left >= lo:
                yield (left,)
            return
        for first in range(lo, quot(left,count)+1):
            for tail in tuples(left-first, first, count-1):
                yield (first,)+tail


    # Exhaustive ordered-by-size slices in hundredths of the exponent.
    shapes = debit = losses = 0
    for k in range(2,8):
        for ts in tuples(200,26,k):
            shapes += 1
            idx = range(k)
            small = [i for i in idx if ts[i] < 87]
            short = {ij for ij in combinations(idx,2) if sum(ts[i] for i in ij) < 87}
            triples = sum(sum(ts[i] for i in ijk) < 87 for ijk in combinations(idx,3))
            split = any(87 <= sum(ts[i] for i in a) <= 113
                        for j in range(1,k) for a in combinations(idx,j))
            h10 = 10-10*len(small)+4*len(short)-triples
            if not split:
                losses += int(h10 < 0)
                assert h10 <= 0
                if k == 3 and len(small) == 3:
                    assert h10 == -20 and not short
                else:
                    assert -h10 <= 6*len(short)
            if k == 4:
                marked = Counter()
                for i,j,r,s in permutations(idx):
                    x,y,t,v = (ts[b] for b in (i,j,r,s))
                    if min(x,y)>26 and x+y<87 and 87-x<t<113-x:
                        assert split and t>26 and v>26 and y+v>87
                        pair = tuple(sorted((i,j)))
                        assert pair in short
                        marked[pair] += 1
                        debit += 1
                assert all(0 < count <= 4 for count in marked.values())
    assert debit and losses
    print("exponent slices, negative losses, ordered debit witnesses", shapes, losses, debit)

    # All small-window integers, including repeated factors. Sieve by multiples.
    tests = 0
    for n in (19, 29, 64, 100, 128, 191, 257):
        X = n*n
        A = next(d for d in range(1,n+1) if d**100 >= n**87)
        Z = next(d for d in range(1,n+1) if d**50 >= n**13)
        vals = [0]*(2*X+1)
        split = bytearray(2*X+1)
        for d in range(1,A):
            ps = blocks(d)
            if any(p != b for p,b in ps):
                continue
            j = sum(p >= Z for p,b in ps)
            c = (-1)**len(ps)*(10,10,4,1,0)[min(j,4)]
            for m in range((1+quot(X,d))*d, 2*X+1,d):
                vals[m] += c
        for u in range(A,isqrt(2*X)+1):
            for v in range(max(u,1+quot(X,u)),quot(2*X,u)+1):
                split[u*v] = 1
        for m in range(X+1,2*X+1):
            assert vals[m]*(1-split[m]) <= 10*prime[m]
            if prime[m]:
                assert vals[m] == 10 and not split[m]
            tests += 1
        # Exact unweighted short vs long rounding in tenths.
        assert abs(X*sum(vals[X+1:X+2*n+1])-2*n*sum(vals[X+1:])) <= 10*(X+2*n)*(A-1)
    print("integer sieve, long and short rounding", tests)


    # Directed upper rounding on -log(1-u), independent of the odd series.
    scale = 10**20


    def up(n,d):
        return -quot(-n,d)


    def logcap(a,b):
        assert b <= a <= 4*b
        u = a-b
        v = scale
        s = 0
        for j in range(1,121):
            v = up(v*u,a)
            s += up(v,j)
        return s+up(v*u,121*b)


    assert logcap(100,57)*100 < 57*scale


    def caps(N):
        T = Q = 0
        # Uniform panels in units of one hundredth divided by N.
        D = 100*N
        for i in range(N):
            l = 26*N+61*i
            r = l+61
            T += up(4*61*D*logcap(87*N,113*N-r),3*l*(2*D-l))
            l = 52*N+35*i
            r = l+35
            Q += up(114*35*logcap(r-26*N,26*N),26*l)
        return Rat(T,scale), Rat(Q,scale)


    a, z = Rat(87,100), Rat(13,50)
    assert 8*z > 2 and 4*z > a and 3*z < a and z+2*a == 2
    decrease = 4*z*(a-2*z)**2
    assert decrease == Rat(637,5000)
    for N in (1024,4096):
        T,Q = caps(N)
        net = 1-T-Rat(3,5)*(Q-decrease)
        assert T < Rat(455876,10**6) and Q < Rat(1017134,10**6)
        assert net > Rat(1028,100000)
        if N == 1024:
            assert (ceilrat(T*10**6),ceilrat(Q*10**6),int(net*10**6)) == (455876,1017134,10284)
        print("panels, upper T Q and lower net in billionths",N,ceilrat(T*10**9),
              ceilrat(Q*10**9),int(net*10**9))
    better = decrease*Rat(1,(a*(2-a))**2)
    strong = 1-T-Rat(3,5)*(Q-better)
    assert strong > Rat(14018301,10**9)
    print("paired AM-GM debit, lower net billionths",better,int(strong*10**9))
    print("PASS finite coefficients and rational inequalities only")


def part_4():
    print("Part 4")
    import ast
    from collections import Counter
    from fractions import Fraction as Rat
    from functools import cache
    from hashlib import sha256
    from itertools import product, zip_longest
    from math import prod
    from pathlib import Path

    src = Path(__file__).read_bytes()
    if not __debug__:
        raise RuntimeError("enable assertions")
    assert bytes([47]) not in src
    tree = ast.parse(src)
    for node in ast.walk(tree):
        assert not isinstance(node, (ast.Div, ast.FloorDiv))
        if isinstance(node, ast.Constant):
            assert type(node.value) in (int, bool, bytes, str, type(None))
        if isinstance(node, ast.Name):
            assert node.id not in {"flo"+"at", "complex", "eval", "exec"}
    print("AST OK", sha256(src).hexdigest())

    # Coefficient tuples, constant first. Trial division, including repeated primes.
    one = (1,)
    minus = (2,)


    def trim(a):
        while a and not a[-1]:
            a.pop()
        return tuple(a)


    def code(a):
        return sum(x*3**i for i, x in enumerate(a))


    def add(a, b, sign=1):
        return trim([(x+sign*y) % 3 for x, y in zip_longest(a, b, fillvalue=0)])


    def neg(a):
        return tuple((-x) % 3 for x in a)


    def mul(a, b):
        c = [0]*(len(a)+len(b)-1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    c[i+j] += x*y
        return trim([x % 3 for x in c])


    def divide(a, b):
        assert b[-1] == 1
        r = list(a)
        v = [0]*(len(a)-len(b)+1)
        for i in reversed(range(len(v))):
            x = v[i] = r[i+len(b)-1]
            if x:
                for j, y in enumerate(b):
                    r[i+j] = (r[i+j]-x*y) % 3
        return trim(v), trim(r)


    @cache
    def mon(n):
        return tuple(t[::-1]+one for t in product(range(3), repeat=n))


    def deg(a):
        return len(a)-1


    primes = []
    fac = {one: ()}
    for n in range(1, 9):
        for a in mon(n):
            for p in primes:
                if 2*deg(p) > n:
                    break
                b, rem = divide(a, p)
                if not rem:
                    fac[a] = (p,)+fac[b]
                    break
            if a not in fac:
                primes.append(a)
                fac[a] = (a,)
    lam = {a: deg(ps[0]) if len(set(ps)) == 1 else 0 for a, ps in fac.items()}
    mu = {a: (-1)**len(ps) if len(set(ps)) == len(ps) else 0 for a, ps in fac.items()}
    support = {j: [a for a in mon(j) if lam[a]] for j in range(1, 9)}
    for j, s in support.items():
        assert sum(lam[a] for a in s) == 3**j


    def density(a):
        return prod(Rat(3**deg(p)-1, 3**deg(p)-2) for p in set(fac[a]))


    def show(x):
        if isinstance(x, (list, tuple)):
            return "["+",".join(map(show, x))+"]"
        return str(x)


    def exact(n, d):
        k, r = divmod(n, d)
        assert r == 0
        return k


    def units(h, a):
        return set(fac[h]).isdisjoint(fac[a])


    def census(d, C):
        # Generate h from ordered pairs. A reflected nonunit pair must coincide.
        N = 3**d
        g, pairs, free = Counter(), Counter(), Counter()
        for a, b in product(support[d], repeat=2):
            h = neg(add(a, b))
            free[h] += lam[a]*lam[b]
            if a != b:
                assert units(h, a) and units(h, b)
                g[h] += lam[a]*lam[b]
                pairs[h] += int(lam[a] == lam[b] == d)
        cols = {h: [0]*(d-1) for h in mon(d)}
        for j in range(1, d):
            for a, b in product(support[d], support[j]):
                # Unequal powers of a common prime are not units.
                if fac[a][0] != fac[b][0]:
                    for sign in (1, -1):
                        cols[add(a, b, -sign)][j-1] += sign*lam[a]*lam[b]
        assert sum(g.values())+sum(lam[a]**2 for a in mon(d)) == N*N
        # Project the actual convolution by conditional averages on each line.
        # At degrees five and six the finite lines are evaluation at 0,1,2.
        lines = []
        if d >= 5:
            for t in range(3):
                lines.append({h: sum(x*t**j for j, x in enumerate(neg(h))) % 3 for h in mon(d)})
            top = Counter()
            for a in support[d]:
                top[a[-2]] += lam[a]
            assert len(top) == 3 and len(set(top.values())) == 1
            print("TOP masses", d, [top[i] for i in range(3)])
        masses = []
        for line in lines:
            agg = Counter()
            for h in mon(d):
                agg[line[h]] += free[h]
            masses.append(agg)
        err = norm = 0
        for h, c in cols.items():
            assert free[h]-g[h] == lam[h]**2 and pairs[h] % 2 == 0
            dev = 0
            for line, agg in zip(lines, masses):
                r = line[h]
                dev += Rat(3*agg[r], N*N)-1-Rat(2 if not r else -1, 4)
            err += dev**2
            norm += (C*density(h)-Rat(g[h], N))**2
            norm += sum(Rat(2*x*x, N*3**j) for j, x in enumerate(c, 1))
        print("ALL", d, N, sum(not g[h] for h in cols), sum(not pairs[h] for h in cols),
              sum(not any(c) for c in cols.values()), sum(g.values()), 1+2*len(lines),
              Rat(err, N), Rat(norm, N))
        return {h: (g[h], free[h], pairs[h], c) for h, c in cols.items()}


    def residue_data(h):
        d = deg(h)
        residues = [a for j in range(d) for a in mon(j) if units(h, a)]
        group = residues + list(map(neg, residues))
        index = {a: i for i, a in enumerate(group)}
        size = len(group)
        assert size == 3**d*prod(Rat(3**deg(p)-1, 3**deg(p)) for p in set(fac[h]))
        rows, diag = [], []
        for j in range(1, d+3):
            v = [0]*size
            sq = 0
            for a in support[j]:
                if units(h, a):
                    v[index[divide(a, h)[1]]] += lam[a]
                    sq += lam[a]**2
            rows.append(v)
            diag.append(sq)

        @cache
        def perm(i):
            return [index[divide(mul(group[i], x), h)[1]] for x in group]

        # Work in the full group, including the principal component.
        # A = (1-3u)L has degree at most d. Recover its logarithmic derivative
        # with regular representation permutations, then add back 3**n at identity.
        previous = Counter({0: 1})
        operators = []
        for j in range(1, d+1):
            current = Counter({index[a]: 1 for a in mon(j) if units(h, a)}) if j < d else Counter(range(size))
            coeff = current.copy()
            coeff.subtract({i: 3*x for i, x in previous.items()})
            operators.append([(i, x, perm(i)) for i, x in coeff.items() if x])
            previous = current
        history = [[]]
        half = exact(size, 2)
        moments = [Rat((d-1)**2)]
        for n in range(1, 15*d):
            v = [0]*size
            if n <= d:
                for i, x, _ in operators[n-1]:
                    v[i] = n*x
            for j, op in enumerate(operators[:n-1], 1):
                old = history[n-j]
                for _, x, dest in op:
                    for k, t in zip(dest, old):
                        v[k] -= x*t
            history.append(v)
            u = v.copy()
            u[0] += 3**n
            if n <= len(rows):
                assert u == rows[n-1]
            assert min(u) >= 0
            assert sum(u) == 3**n-sum(deg(p) for p in set(fac[h]) if n % deg(p) == 0)
            moments.append(Rat(sum((x-y)**2 for x, y in zip(u, u[half:])), 3**n))
        # Explicit extensions of chi(-1)=-1. Values are exponents of a primitive
        # size-th root. Each generator has order b modulo the old subgroup.
        chars = [{0: 0, half: half}]
        for i in range(size):
            if i in chars[0]:
                continue
            shift = perm(i)
            power = [0]
            t = i
            while t not in chars[0]:
                power.append(t)
                t = shift[t]
            b = len(power)
            pos = [perm(k) for k in power]
            chars = [{row[j]: (v+a*w) % size for a, row in enumerate(pos) for j, v in ch.items()}
                     for ch in chars for w in range(exact(ch[t], b), size, exact(size, b))]
        assert len(chars) == half and all(len(ch) == size and ch[half] == half for ch in chars)
        # Pack nonnegative polynomial coefficients into base 2**40. Products
        # and sums cannot carry. Average all Galois conjugates by Ramanujan sums.
        assert half*3**(2*len(rows)) < (1 << 40)
        sums = [[0]*len(rows) for _ in rows]
        for ch in chars:
            direct = [1 << (40*ch[j]) for j in range(size)]
            conjugate = [1 << (40*((-ch[j]) % size)) for j in range(size)]
            left, right = [[sum(t*a for t, a in zip(v, base) if t) for v in rows]
                           for base in (direct, conjugate)]
            for i, x in enumerate(left):
                for j in range(i+1):
                    sums[i][j] += x*right[j]
        divisors = [(1, [1]*size)]
        ram = divisors[0][1]
        for b in range(2, size+1):
            if size % b == 0:
                ram = [(b*int(k % b == 0)-sum(R[k] for a, R in divisors if b % a == 0))
                       for k in range(size)]
                divisors.append((b, ram))
        P = [[0]*len(rows) for _ in rows]
        for i, v in enumerate(rows):
            for j in range(i+1):
                raw = sums[i][j].to_bytes(10*size, 'little')
                z = sum(int.from_bytes(raw[5*k:5*k+5], 'little')*ram[k % size] for k in range(2*size))
                value = exact(z, ram[0]*half)
                assert value == sum(x*(rows[j][a]-rows[j][(a+half) % size]) for a, x in enumerate(v))
                P[i][j] = P[j][i] = value
            assert Rat(P[i][i], 3**(i+1)) == moments[i+1]
        perm.cache_clear()
        return P, diag, half, moments


    def fejer(h, moments):
        d = deg(h)
        band = range(13*d+1, 15*d)
        lhs = sum((d-abs(n-14*d))*moments[n] for n in band)
        rhs = sum((d-abs(k))*moments[abs(k)] for k in range(1-d, d))
        assert 0 <= lhs <= rhs < Rat(4*d**3, 3)
        n = min(band, key=moments.__getitem__)
        cap = prod(Rat(3**deg(p), 3**deg(p)-1) for p in primes if deg(p) <= d)
        # Mobius inversion over integer divisors for the prime count.
        def weighted_primes(k):
            t = k
            factors = []
            for i in range(2, k+1):
                if t % i == 0:
                    factors.append(i)
                    while t % i == 0:
                        t = exact(t, i)
            return sum((-1)**sum(bits)*3**exact(k, prod(p for p, b in zip(factors, bits) if b))
                       for bits in product((0, 1), repeat=len(factors)))
        D = sum(k*weighted_primes(k) for k in range(1, n+1) if n % k == 0)
        D -= sum(deg(p)**2 for p in set(fac[h]) if n % deg(p) == 0)
        gap = Rat(D, 3**n)-moments[n]-cap
        assert gap > 2*d and cap < 9*d and moments[n] < Rat(4*d, 3)
        print("FEJER", show([code(neg(h)), n, moments[n], cap, gap]))


    def spectrum(P, D, K, d, M, C, ring):
        # Sparse bivariate polynomials in C and theta, theta**d=3.
        def plus(*args):
            z = Counter()
            for p in args:
                z.update(p)
            return {k: v for k, v in z.items() if v}

        def times(a, b):
            z = Counter()
            for (i, j), x in a.items():
                for (k, l), y in b.items():
                    e, r = divmod(j+l, d)
                    z[i+k, r] += x*y*3**e
            return {k: v for k, v in z.items() if v}

        def weight(j):
            z = Counter()
            for t in ((1, 2) if ring else (0,)):
                e, r = divmod(-t*j, d)
                z[0, r] += Rat(1, 3**(j-e))
            return z

        I = range(M)
        w = [weight(j+1) for j in I]
        E = [[{(0, 0): P[i][j]-(D[i] if i == j else 0),
               (1, 0): -K[i] if i == j else 0} for j in I] for i in I]
        A = [[times(E[i][j], w[j]) for j in I] for i in I]
        A2 = [[plus(*(times(A[i][k], A[k][j]) for k in I)) for j in I] for i in I]
        hs = plus(*(times(times(w[i], w[j]), times(E[i][j], E[i][j])) for i in I for j in I))
        assert hs == plus(*(A2[i][i] for i in I))
        traces = [plus(*(A[i][i] for i in I)), hs,
                  plus(*(times(A2[i][j], A2[j][i]) for i in I for j in I))]
        def coeff(p, r):
            return [p.get((k, r), 0) for k in range(1+max((i for i, j in p if j == r), default=0))]
        if M > d:
            print("RING_POLY" if ring else "DISK_POLY",
                  show([coeff(p, r) for p in traces for r in range(d if ring else 1)]))
            if not ring:
                # Determinant by subset expansion. Descending powers of lambda.
                @cache
                def det(cols):
                    if not cols:
                        return [{(0, 0): 1}]
                    i = M-len(cols)
                    ans = [{} for _ in range(len(cols)+1)]
                    for pos, j in enumerate(cols):
                        if i != j and not A[i][j]:
                            continue
                        sign = {(0, 0): (-1)**pos}
                        for k, p in enumerate(det(cols[:pos]+cols[pos+1:])):
                            t = times(sign, p)
                            if i == j:
                                ans[k] = plus(ans[k], t)
                            ans[k+1] = plus(ans[k+1], times({(0, 0): -1}, times(t, A[i][j])))
                    return ans
                print("DET", show([coeff(p, 0) for p in det(tuple(I))]))
        return [[sum(x*C**k for k, x in enumerate(coeff(p, r))) for r in range(d if ring else 1)]
                for p in traces+[A[d-1][d-1]]]


    def bridge(h, g):
        a = exact(deg(h), 2)
        H = neg(h)
        B = Bx = full = term = 0
        G = []
        for m in mon(a):
            row = []
            for t in mon(a):
                f = add(H, mul(m, t), -1)
                row.append(mu[f])
                B += mu[m]*mu[f]
                if units(h, m) and units(h, t):
                    Bx += mu[m]*mu[f]
            G.append(row)
        # Extract the balanced part by grouping divisors of F first.
        for f in mon(2*a):
            if not units(h, f):
                continue
            v = add(H, f, -1)
            def by_degree(x):
                c = Counter()
                for bits in product((0, 1), repeat=len(set(fac[x]))):
                    k = sum(deg(p)*e for p, e in zip(sorted(set(fac[x])), bits))
                    c[k] -= k*(-1)**sum(bits)
                assert sum(c.values()) == lam[x]
                return c
            r, s = by_degree(f), by_degree(v)
            full += sum(r.values())*sum(s.values())
            term += r[a]*s[2*a]
        assert full == g and term == 2*a*a*Bx
        t4 = sum(sum(x*y for x, y in zip(u, v))**2 for u, v in product(G, repeat=2))
        assert max(B**4, Bx**4) <= 3**(4*a)*t4
        print("BRIDGE", code(H), B, t4, Bx, g, term)
        if a == 1:
            # Full mask and frequency sum, including all repeated rows and columns.
            def mask(u, x, y):
                z = 0
                for b in divisors:
                    if divide(x, b)[1] or divide(y, b)[1]:
                        continue
                    q, r = divide(u, mul(b, b))
                    if not r and units(b, q):
                        z += mu[q]
                return z
            divisors = [b for j in range(3) for b in mon(j) if mu[b]]
            counts = Counter()
            for m, n, t, u in product(mon(1), repeat=4):
                x, y, z, w = [add(H, mul(r, s), -1) for r, s in ((m,t), (n,u), (m,u), (n,t))]
                pp = mul(z, w)
                shift = mul(H, mul(add(m, n, -1), add(t, u, -1)))
                assert add(pp, mul(x, y), -1) == shift
                for v in mon(4):
                    counts[add(pp, v, -1)] += mask(add(v, shift, -1), x, y)*mask(v, z, w)
            low = high = count = imag_low = imag_high = 0
            for theta in product(range(3), repeat=4):
                bins = Counter()
                for delta, val in counts.items():
                    bins[sum(i*j for i, j in zip(theta, delta)) % 3] += val
                # Twice the real part. The sets are invariant under conjugation.
                value = 2*bins[0]-bins[1]-bins[2]
                if any(all(sum(i*j for i, j in zip(theta[k:], b)) % 3 == 0
                           for k in range(3)) for b in mon(0)+mon(1)):
                    low += value
                    count += 1
                    imag_low += bins[1]-bins[2]
                else:
                    high += value
                    imag_high += bins[1]-bins[2]
            assert count == 9 and imag_low == imag_high == 0
            assert low+high == 2*81*t4
            print("MASK", code(H), Rat(low, 2*81**2), Rat(high, 2*81**2), Rat(t4, 81))


    def check(h, data, C):
        d, H = deg(h), code(neg(h))
        g, g0, pairs, c = data
        P, D, nch, moments = residue_data(h)
        assert P[d-1][:d-1] == c and D[d-1]-P[d-1][d-1] == g
        # Direct signed shift densities, no Euler generating series.
        K = [0]*(d-1)
        for r in range(3):
            diff = sum(density(mul(h, b)) for j in range(r) for b in mon(j))*2
            refl = sum(density(mul(h, b)) for b in mon(r))
            K.append(3**(d+r)*(diff-refl))
        print("CASE", d, H, code(h), nch, g, g0, pairs, show(c), density(h))
        print("P", show(P), "D", show(D), "KperC", show(K))
        for M in (d, d+2):
            disk = [v[0] for v in spectrum(P, D, K, d, M, C, False)]
            ann = spectrum(P, D, K, d, M, C, True)
            x = C*density(h)-Rat(g, 3**d)
            assert disk[-1] == x and ann[-1] == [x*Rat(4, 9)]+[0]*(d-1)
            if M == d:
                y = sum(Rat(t*t, 3**(i+d)) for i, t in enumerate(c, 1))
                assert disk[:3] == [x, x*x+2*y, x**4+4*x*x*y+2*y*y]
            print("DISK", M, show(disk))
            print("ANN", M, show(ann))
        fejer(h, moments)
        if d % 2 == 0:
            bridge(h, g)


    print("ALL d count zero no_pairs zero_column sum_g finite_count low_MSE mean_HS2")
    print("DISK and ANN give trace, HS squared, fourth trace, Rayleigh quotient")
    assert Rat(1, 80)-Rat(1, 101) > Rat(1, 500)
    assert Rat(3, 40)-Rat(6, 200) > Rat(1, 24)
    assert Rat(101, 100)*(Rat(1, 12)-Rat(6, 200))-Rat(1, 100) > Rat(1, 25)
    for j in range(1, 9):
        assert lam[(1,)+(0,)*(j-1)+one]-lam[(2,)+(0,)*(j-1)+one] == 2*int(j in (2, 6))
    for d in range(2, 7):
        # First omitted contribution in units of the exact singular series.
        extra = sum((Rat(1, 3**(d+1)-2) for p in primes if deg(p) == d+1), Rat(0))
        assert extra > Rat(1, 2*(d+1))
        print("OMITTED", d, 2*d+1, extra)
        C = prod(1-Rat(1, (3**deg(p)-1)**2) for p in primes if deg(p) <= d)
        data = census(d, C)
        cases = [next(p for p in primes if deg(p) == d), (0,)*d+one, (0,)*(d-1)+(1, 1)]
        if d == 4:
            cases.append(mul((1, 0, 1), (2, 1, 1)))
        for h in cases:
            check(h, data[h], C)
    print("PASS")


def part_5():
    print("Part 5")
    import ast
    from collections import Counter
    from fractions import Fraction as F
    from itertools import combinations, product
    from math import comb, gcd, prod
    from pathlib import Path

    tree = ast.parse(Path(__file__).read_text())
    assert __debug__
    for node in ast.walk(tree):
        assert not isinstance(node, (ast.Div, ast.FloorDiv))
        if isinstance(node, ast.Constant):
            assert type(node.value) in (str, bytes, int, bool, type(None))
        if isinstance(node, ast.Name):
            assert node.id not in ('float', 'complex', 'eval', 'exec')
    print('AST exact, assertions enabled')


    def rank(rows, p):
        pivots = {}
        for r in rows:
            a = [x % p for x in r]
            for j in range(len(a)):
                if a[j]:
                    if j not in pivots:
                        pivots[j] = [x * pow(a[j], -1, p) % p for x in a]
                        break
                    a = [(x - a[j]*y) % p for x, y in zip(a, pivots[j])]
        return len(pivots)


    def det(a):
        if not a:
            return 1
        return sum((-1)**i * x * det([r[:i] + r[i+1:] for r in a[1:]])
                   for i, x in enumerate(a[0]) if x)


    def mm(a, b):
        return [[sum(x*y for x, y in zip(r, c)) for c in zip(*b)] for r in a]


    def tr(a):
        return sum(r[i] for i, r in enumerate(a))


    def minor(a, i, j):
        return [[a[u][v] for v in j] for u in i]


    def exterior(a, m):
        return sum(det(minor(a, I, I)) for I in combinations(range(len(a)), m))


    def block():
        for c in ([[2, 1], [0, 3], [-1, 1]], [[1, 2], [2, 4], [0, 0]]):
            d = mm(list(zip(*c)), c)
            for a, b, e in product(range(-2, 3), repeat=3):
                x = [[a, b], [b, e]]
                def coeff(sign):
                    mat = [[0]*3 + row for row in c] + [
                        list(col) + [sign*v for v in r] for col, r in zip(zip(*c), x)]
                    sq = mm(mat, mat)
                    return [exterior(sq, j) for j in range(6)]
                v = coeff(1)
                assert v == coeff(-1) and v[5] == 0 and v[4] == det(d)**2
                if det(d):
                    inv = [[F(d[1-i][1-j]*(-1)**(i+j), det(d)) for j in range(2)] for i in range(2)]
                    u = mm(inv, x)
                    assert v[3] == v[4]*(2*tr(inv) + tr(mm(u, u)))
        print('block k=2 r=3 full and deficient, 250 cases')


    # Polynomial tuples, lowest term first. Generate all prime powers by a sieve.
    def trim(t):
        t = tuple(t)
        while t and not t[-1]:
            t = t[:-1]
        return t


    def add(a, b, s=1, p=3):
        return trim((x+s*y) % p for x, y in zip(a+(0,)*len(b), b+(0,)*len(a)))


    def mul(a, b, p=3):
        c = [0]*(len(a)+len(b))
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i+j] = (c[i+j]+x*y) % p
        return trim(c)


    def rem(a, b, p=3):
        while len(a) >= len(b):
            a = add(a, (0,)*(len(a)-len(b))+b, -a[-1], p)
        return a


    def layer(h, p=3):
        return [v+(1,) for v in product(range(p), repeat=h)]


    def sieve(n, p=3):
        primes, von = set(), {}
        for h in range(1, n+1):
            for f in layer(h, p):
                if all(rem(f, g, p) for g in primes if 2*(len(g)-1) <= h):
                    primes.add(f)
                    u = f
                    while len(u) <= n+1:
                        von[u] = h
                        u = mul(u, f, p)
        return primes, von


    primes, von = sieve(5)


    def sectors(n):
        # Complementary masks with the sign of the column shuffle.
        masks = range(1 << n)
        sizes = []
        for k in range(n+1):
            a = [i for i in masks if i.bit_count() == k]
            b = [i for i in masks if i.bit_count() == n-k]
            mat = [[0 if i & j else (-1)**sum((i >> (t+1)).bit_count()
                    for t in range(n) if j & (1 << t)) for j in b] for i in a]
            assert rank(mat, 2) == rank(mat, 3) == comb(n, k)
            sizes.append(len(mat))
        return sizes


    def shifts(H, expected):
        h = len(H)-1
        group = [trim(u) for u in product(range(3), repeat=h)]
        S = [v for v in group if add(H, v) in primes]
        right = [add((), v, -1) for v in S]
        g = len(set(S) & set(right))
        labels = S+right
        D = set(labels)
        ranks, flat = [], []
        for v in group:
            mat = [[int(add(a, b, -1) == v) for b in labels] for a in labels]
            size = len(D & {add(b, v) for b in D})
            ll = minor(mat, range(len(S)), range(len(S)))
            for p in (2, 3):
                assert rank(mat, p) == size
                assert rank(ll, p) == sum(add(b, v) in S for b in S)
            ranks.append(size)
            flat.append(sum(mat, []))
        assert rank(flat, 2) == rank(flat, 3) == len(group)
        assert ranks[0] == 2*len(S)-g and sum(ranks) == len(D)**2
        assert (len(S), g, max(ranks[1:])) == expected
        best = []
        for n in range(1, 7):
            sizes = sectors(n)
            mx = max(prod(t) for t in product(sizes, repeat=g))
            assert mx == comb(n, divmod(n, 2)[0])**g
            best.append(mx)
        print('H', H, 's,g', len(S), g, 'rank0', ranks[0], 'other ranks', sorted(Counter(ranks[1:]).items()),
              'span both', len(flat), 'exp(M_1..6)', best)
        if h == 4:
            assert 80000 * 5**64 < 6**64
            for a in group:
                if a and a[0] and not rem(a, (2, 0, 1)):
                    assert any(not rem(add(H, a, s), q) for q in layer(2) for s in (-1, 1))
            assert add(H, mul((2, 0, 1), (1, 1)), -1) == mul((2, 1, 1), (2, 1, 1))
        if h == 3:
            B = {add(H, v) for v, w in zip(S, right) if w in S and v > w}
            assert len(B) == 2
            defects = {(q, a) for q in primes for i in range(h+2-len(q)) for a in layer(i)
                       if (mul(q, a) in B) != (a in B)}
            assert defects == {(q, (1,)) for q in B}


    def binary():
        s = {f[:-1] for f in sieve(4, 2)[0] if len(f) == 5}
        for b in list(product(range(2), repeat=4))[1:]:
            def plus(a, x):
                return tuple(i ^ j for i, j in zip(a, x))
            d = s | {plus(v, b) for v in s}
            def overlap(x):
                return sum(plus(v, x) in d for v in d)
            assert len(s) == 3 and overlap(b) == len(d)
            assert all(overlap(x) == overlap(plus(x, b)) for x in product(range(2), repeat=4))
        print('binary quartic quotient all 15 differences')


    # Exact polynomials in x. Use det(I+tA)det(I-tA) to obtain e_j(A squared).
    def polyadd(*args):
        return trim(sum(t[i] for t in args if i < len(t)) for i in range(max(map(len, args))))


    def polymul(a, b, sign=1):
        c = [0]*(len(a)+len(b))
        for i, u in enumerate(a):
            for j, v in enumerate(b):
                c[i+j] += sign*u*v
        return trim(c)


    def polydet(a):
        if not a:
            return (1,)
        return polyadd(*(polymul(v, polydet([r[:i]+r[i+1:] for r in a[1:]]), (-1)**i)
                         for i, v in enumerate(a[0])))


    def disk(H):
        h = len(H)-1
        n = h+1
        bad = [p for p in primes if len(p) <= len(H) and not rem(H, p)]
        b = 3-sum(len(q) == 2 for q in bad)
        layers = [[(u, rem(u, H), w) for u, w in von.items()
                   if len(u) == i+1 and all(rem(u, q) for q in bad)] for i in range(1, n+1)]
        R = [[sum(w*v*((r == s) - int(not add(r, s))) for a, r, w in row for f, s, v in col if a != f)
              for col in layers] for row in layers]
        assert R[h-1][h-1] == {2:-8, 3:-42, 4:-48}[h]
        units = [trim(t) for t in product(range(3), repeat=h)
                 if all(rem(trim(t), q) for q in bad)]
        w = {a:von.get(add(H,a),0) for a in units}
        scale = F(3**h,len(w))**2
        edges = {a:F(scale-w[a]*w[add((),a,-1)],3**h) for a in units}
        if h == 2:
            assert Counter(edges.values()) == {F(1,4):2,F(1,36):4}
            assert sum(x*x for x in edges.values()) == F(83,648)
        if h < 4:
            basis = {a:[1, a[0], a[1] if len(a)>1 else 0, int(a==(1,))] for a in units}
            tests = [[sum(basis[a][i]*basis[add((),a,-1)][j]*edges[a] for a in units)
                      for j in range(4)] for i in range(4)]
            assert det(tests)**2 == {2:F(1,5308416),3:F(81,268435456)}[h]
        if h == 3:
            assert R == [[0,0,0,4],[0,0,-4,-4],[0,-4,-42,5],[4,-4,5,-260]]
        A = [[trim([F(t, 3**(j+1)), (i == j)*({h-1:1, h:1+b}.get(i, 0))])
              for j, t in enumerate(row)] for i, row in enumerate(R)]
        u = [polyadd(*(polydet(minor(A, I, I)) for I in combinations(range(n), m))) for m in range(n+1)]
        results = []
        for m in range(1, n+1):
            e = polyadd(*(polymul(u[j], u[2*m-j], (-1)**(m+j)) for j in range(n+1) if 0 <= 2*m-j <= n))
            assert len(e) <= 5
            indices = list(combinations(range(n), m))
            assert e == polyadd(*(polymul(polydet(minor(A,I,J)), polydet(minor(A,J,I)))
                                  for I in indices for J in indices))
            results.append(e)
        assert len(results[0]) == 3
        if h == 3:
            assert results[-1] == (F(65536, 3**20),)
        if h == 2:
            assert len(results[-1]) == 3
        if h == 4:
            assert not results[-1]
        print('disk h', h, 'R', R, 'degrees', [len(e)-1 for e in results])
        for j, e in enumerate(results, 1):
            print(' e', j, ' '.join(map(str, e)) or 'zero')


    def factors(n):
        ans = Counter()
        p = 2
        while p*p <= n:
            while n % p == 0:
                ans[p] += 1
                n = divmod(n, p)[0]
            p += 1
        if n > 1:
            ans[n] += 1
        return ans


    def characters(N):
        generators = {6: [(5,2)], 12: [(5,2),(7,2)], 28: [(3,6),(13,2)], 74: [(39,36)]}[N]
        order = max(k for g, k in generators)
        box = list(product(*(range(k) for g, k in generators)))
        coords = {prod(pow(g, i, N) for i, (g,k) in zip(v, generators)) % N:v for v in box}
        assert set(coords) == {a for a in range(N) if gcd(a, N) == 1} and len(coords) == len(box)
        C = [{a:sum(x*y*divmod(order,k)[0] for x,y,(g,k) in zip(v,w,generators)) % order
              for a,w in coords.items()} for v in box]
        assert all((c[a]+c[b]) % order == c[a*b % N] for a,b in product(coords, repeat=2) for c in C)
        return order, C


    def reduce_root(a, n):
        # Cyclotomic relations for orders two, six and thirty-six.
        z = list(a)
        if n == 2:
            return (z[0]-z[1],)
        t = divmod(n, 6)[0]
        for i in reversed(range(2*t, n)):
            z[i-t] += z[i]
            z[i-2*t] -= z[i]
        return tuple(z[:2*t])


    def euler(N):
        n, C = characters(N)
        U = list(C[0])
        odd = [c for c in C if c[N-1]]
        assert len(odd)*2 == len(U)
        for a,b in product(U, repeat=2):
            h = Counter((c[a]-c[b]) % n for c in odd)
            h[0] -= len(odd)*((a == b)-(a+b == N))
            assert not any(reduce_root([h[j] for j in range(n)], n))
        for p in sorted(set(factors(N)) | {5,11}):
            m = N
            while m % p == 0:
                m = divmod(m,p)[0]
            # Inertia-fixed odd permutation space. Compute det(1-X Fr) by orbits.
            unit = {i for i in range(m) if gcd(i,m) == 1}
            reps = sorted(i for i in unit if i < m-i)
            mat = [[trim([int(i == j), int((p*j+i) % m == 0)-int((p*j-i) % m == 0)])
                    for j in reps] for i in reps]
            inv = polydet(mat)
            # Independently descend each character to its minimal conductor.
            exps = []
            for c in odd:
                d = next(d for d in range(1,N+1) if N % d == 0 and
                         all(c[a] == 0 for a in U if (a-1) % d == 0))
                if d % p:
                    exps.append(c[next(a for a in U if (a-p) % d == 0)])
            assert len(exps) == len(reps)
            for j in range(len(exps)+1):
                h = Counter(sum(I) % n for I in combinations(exps,j))
                h[0] -= (-1)**j * (inv[j] if j < len(inv) else 0)
                assert not any(reduce_root([h[k] for k in range(n)], n))
            if N % p == 0:
                print('Euler', N, p, 'correction low first', inv)


    def fourier(N, weights):
        # C scaled by d is a convolution. Evaluate its product row-by-row using
        # character differences. All coefficients live in the integral group ring.
        n,C = characters(N)
        d = len(C)
        U = sorted(C[0])
        E = [1 if not c[N-1] else -1 for c in C]
        idx = {tuple(c[a] for a in U):i for i,c in enumerate(C)}
        diff = [[idx[tuple((c[a]-z[a]) % n for a in U)] for z in C] for c in C]
        def transform(w):
            out = []
            for c in C:
                row = [0]*n
                for a in U:
                    row[c[a]] += w[a]
                out.append([(i,x) for i,x in enumerate(row) if x])
            return out
        cw = transform(weights)
        other = transform({a:weights[a]*weights[N-a] for a in U})
        # Common translation of row and column indices multiplies both sides by E.
        for i in range(d):
            row = [0]*n
            for k in range(d):
                for a,x in cw[diff[i][k]]:
                    for b,y in cw[k]:
                        row[(a+b) % n] += E[k]*x*y
            for a,x in other[i]:
                row[a] -= d*x
            assert not any(reduce_root(row,n))
        assert all(E[i]*E[j] == E[diff[i][j]] for i,j in product(range(d), repeat=2))
        return sum(weights[a]*weights[N-a] for a in U)


    def tilt(N):
        U = [i for i in range(1,N) if gcd(i,N) == 1]
        omega = {a:sum(factors(a).values()) for a in U}
        raw = {a:int(len(factors(a)) == 1) for a in U}
        prime = {a:int(omega[a] == 1) for a in U}
        sel = {a:raw[a]*(1+(-1)**omega[N-a]) for a in U}
        vals = [fourier(N,w) for w in (prime,raw,sel)]
        if N == 74:
            assert sel[25]*sel[49] == 4 and 74 < 3*25 < 3*49 < 148
        else:
            assert vals == [4,8,0] and (sel[3],sel[9]) == (2,0)
        # Stack every commutator as one matrix.
        B = {a for a in U if 2*a>N and prime[a]*prime[N-a]}
        assert not fourier(N, {a: prime[a]*int(a not in B) for a in U})
        rows = []
        for p in range(2,N):
            if sum(factors(p).values()) != 1:
                continue
            for i in range(p,N,p):
                rows.append([int(j*p == i)*(int(j in B)-int(i in B)) for j in range(1,N)])
        assert all(not any(r[1:]) for r in rows)
        assert rank(rows,2) == rank(rows,3) == 1
        if N == 28:
            assert B == {17,23}
        print('matrix and tilt',N, vals,'D_B',sorted(B),'common codim 1')


    def tags():
        # Work modulo p in F_p[pi] modulo pi^e. Scaled truncated valuations
        # are integers (v(p)=1). Keep full products for the difference bound.
        count = 0
        for p,e in ((2,2),(3,1),(3,3),(5,4)):
            vals = [(), (1,), (2 % p,)] + [(0,)*i+(1,) for i in range(1,e+1)]
            vals = set(map(trim,vals))
            def val(x):
                return next((j for j,a in enumerate(x[:e]) if a), e)
            def ab(x):
                return min(map(val,x)),val(add(x[0], x[1], -1, p))
            pairs = list(product(sorted(vals),repeat=2))
            for x in pairs:
                a,b = ab(x)
                frob = [trim([z[i] if t == 0 and i<len(z) else 0
                              for i,t in map(lambda j: divmod(j,p),range(e))]) for z in x]
                if frob[0] == frob[1]:
                    assert b*p >= e
                    if not frob[0]:
                        assert a*p >= e
                for y in pairs:
                    c,d = ab(y)
                    u,v = ab([mul(i,j,p) for i,j in zip(x,y)])
                    assert v >= min(e,a+d,b+c) and u >= min(e,a+c)
                    assert all(z>=min(r,s) for z,r,s in zip(ab([add(i,j,1,p) for i,j in zip(x,y)]),(a,b),(c,d)))
                    for j in range(1,p):
                        if b*p >= e*j and (y[0]==y[1] or a*p >= e*j):
                            assert v*p >= e*j
                            for k in range(1,p-j):
                                if d*p >= e*k and (x[0]==x[1] or c*p >= e*k):
                                    assert v*p >= e*(j+k)
                                    if a*p >= e*j and c*p >= e*k:
                                        assert u*p >= e*(j+k)
                                    count += 1
                        if not x[0] and val(x[1]) == 0:
                            assert b*p < e*j
                        if b*p >= e*j:
                            assert F(j*(p-1),p*p) <= F(b,e)
        assert count
        print('direct tags ramified and unramified, double implications',count)


    def selectors():
        for p in (3,5,7,11,13):
            for j,k in product(range(1,8), repeat=2):
                a,b = p**j,p**k
                assert (a+b <= 3*a <= 2*(a+b)) == (j == k)
        # Choose the second prime set to split at all five first primes.
        def prime(n):
            return sum(factors(n).values()) == 1
        def choose(i, test):
            return next(n for n in range(17,500000,8) if n%11==i and test(n) and prime(n))
        rows = [choose(i,lambda n:True) for i in range(1,6)]
        cols = [choose(i,lambda n:all(pow(n,divmod(p-1,2)[0],p)==1 for p in rows))
                for i in range(1,6)]
        assert all(pow(p,divmod(q-1,2)[0],q)==1 for p,q in product(rows,cols))
        assert det([[int((a-b)%22==0)-int((a+b)%22==0) for b in cols] for a in rows]) == 1
        print('same-base support and CRT minor',rows,cols)


    def local():
        # Variables u and v. Multiply coefficient polynomials in u to arbitrary
        # fixed v-degree. alpha+beta=a times p to the minus one-half.
        for p,a,g in product((3,5,7,11),range(-3,4),(-1,0,1)):
            den = [(1,)]
            for f in ([(1,),(-1,)], [(1,), (0,0,2-F(a*a,p)), (0,0,0,0,1)], [(1,), (0,0,0,0,-1)]):
                den = [polyadd(*(polymul(den[i],f[k-i]) for i in range(len(den)) if 0 <= k-i < len(f)))
                       for k in range(len(den)+len(f)-1)]
            num = [(1,), (0,-F(g*a,p),1+F(g*g,p),-F(g*a,p)), (0,0,0,0,F(g*g,p))]
            P = []
            for j in range(9):
                t = polyadd(num[j] if j < 3 else (),
                            *(polymul(den[i],P[j-i],-1) for i in range(1,min(j,4)+1)))
                assert len(t) <= 4*j+1
                u = t+(0,)*(4*j+1-len(t))
                assert u == u[::-1] and 1 <= sum(u) <= (j+1)**5
                P.append(t)
        print('LLZ 2.2 polynomial reciprocity 84 cases through v degree 8')


    def szpiro():
        for p in (2,3,5,7):
            i,j = 4+factors(48)[p],6+factors(864)[p]
            limit = max(divmod(i-1,2)[0],divmod(j-1,3)[0])
            hits = []
            for a,b in product(range(40),repeat=2):
                if a >= i and b >= j:
                    continue
                loss = min(3*a,2*b)-a-b
                assert loss <= limit and (loss <= 0 or min(a,b)>0)
                hits.append(loss)
            assert max(hits) == limit
            if p >= 5:
                assert limit == 1 and max(3*(i-1),2*(j-1)) <= 10
            print('Szpiro p',p,'max loss',limit,'zero c4 max B',j-1,'zero c6 max A',i-1)


    def adjacent():
        for n in (4,5,7,8,11,13,16,23,32):
            sign = -1 if n % 2 else 1
            A = 2**n+sign
            fs = factors(A)
            cutoff = divmod(A,2*n+1)[0]
            good = []
            for p,k in fs.items():
                order = next(i for i in range(1,2*n+1) if pow(2,i,p) == 1)
                assert order == (n if sign == -1 else 2*n) and (p-1) % (2*n) == 0
                if k == 1:
                    assert (pow(2,p-1,p*p)-1) % p == 0 and pow(2,p-1,p*p) != 1
                    if p < A:
                        good.append(p)
            divisors = [prod(p**i for p,i in zip(fs,v)) for v in product(*(range(k+1) for k in fs.values()))]
            assert all(d <= cutoff for d in divisors if d < A)
            read = [d for d in divisors if 1<d<=cutoff and gcd(d,divmod(A,d)[0])==1
                    and sum(factors(d).values()) == 1]
            assert sorted(good) == sorted(read)
            assert prod(read)*(A if sum(fs.values()) == 1 else 1) == A
            assert sum(factors(2**n-sign).values()) > 1
            print('n',n,'A',A,'cutoff',cutoff,'proper single',sorted(read))


    if __name__ == '__main__':
        block()
        tags()
        selectors()
        for H,t in zip(((0,0,1),(0,0,2,1),(0,0,0,0,1)),((3,0,6),(8,4,12),(18,0,30))):
            shifts(H,t)
            disk(H)
        binary()
        for N in (6,12,28):
            euler(N)
        for N in (28,74):
            tilt(N)
        local()
        szpiro()
        adjacent()
        print('PASS')

if __name__ == '__main__':
    part_2()
    part_3()
    part_4()
    part_5()
    print('PASS')
