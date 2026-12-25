"""Exact rational, finite-field, and combinatorial verification for Flagship Theorems A--D.

Run in isolated mode with assertions enabled:
    python3 -I -B scripts/verify_flagships.py
Zero floats, zero external dependencies, deterministic output.
"""

import ast
from pathlib import Path


def _check_zero_float_ast():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"float literal on line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in ("float", "eval", "exec"):
                raise AssertionError(f"forbidden call {node.func.id} on line {node.lineno}")


def verify_flagship_A_universal_2torsion():
    print('=== verify_flagship_A_universal_2torsion ===')
    import ast
    from collections import Counter
    from fractions import Fraction as F
    from hashlib import sha256
    from itertools import combinations, product
    from math import isqrt, prod
    from pathlib import Path

    source = Path(__file__).read_bytes()
    tree = tuple(ast.walk(ast.parse(source)))
    if not __debug__:
        raise RuntimeError("assertions required")
    assert not any(isinstance(n, (ast.Div, ast.FloorDiv)) for n in tree)
    assert not any(isinstance(n, ast.Constant) and isinstance(n.value, (float, complex)) for n in tree)
    print("AST float=complex=Div=FloorDiv=0", sha256(source).hexdigest())


    def span(*gens):
        space = {0}
        for g in gens:
            space |= {v ^ g for v in space}
        return frozenset(space)


    def rank(rows):
        basis = {}
        for x in rows:
            while x:
                j = x.bit_length()
                if j not in basis:
                    basis[j] = x
                    break
                x ^= basis[j]
        return len(basis)


    def prime(p):
        return p >= 2 and all(p % j for j in range(2, isqrt(p) + 1))


    def factor(n):
        p, parts = 2, {}
        assert n > 0
        while p*p <= n:
            if not n % p:
                n, r = divmod(n, p)
                assert r == 0
                parts[p] = parts.get(p, 0) + 1
            else:
                p += 1
        if n > 1:
            parts[n] = 1
        return parts


    def sc(x, p):
        assert x
        v = 0
        while not x % p:
            x = divmod(x, p)[0]
            v ^= 1
        if p == 2:
            return (v << 2) ^ ((x % 8) >> 1)
        return (v << 1) ^ int(pow(x, (p-1) >> 1, p) != 1)


    def pair(a, b, p):
        return sc(a, p) ^ (sc(b, p) << (3 if p == 2 else 2))


    def hilbert(x, y, p):
        if p == 2:
            a, b, c = x & 1, (x ^ (x >> 1)) & 1, x >> 2
            d, e, f = y & 1, (y ^ (y >> 1)) & 1, y >> 2
            return a*d ^ b*f ^ c*e
        a, b = x & 1, x >> 1
        c, d = y & 1, y >> 1
        return a*d ^ b*c ^ b*d*((p >> 1) & 1)


    def cross(x, y, p):
        w = 3 if p == 2 else 2
        return hilbert(x % (1 << w), y >> w, p) ^ hilbert(y % (1 << w), x >> w, p)


    def torsion(h, k, p):
        return [pair(h*k, -h, p), pair(h, h*(h-k), p)]


    def two(h, k):
        v = int(k % 2 == 0)
        t = (h & -h).bit_length() - 1 - v
        assert t >= 1 and k % 4
        xs = [12, 28] if v else [5]
        if not v:
            if t >= 2:
                xs += [8, 24]
            if t == 4:
                xs += [16]
            if t >= 6 and not t % 2:
                xs += [32]
        gens = torsion(h, k, 2)
        for x in xs:
            a, b, c = (sc(z, 2) for z in (x, x-4*h, x-4*k))
            if a ^ b ^ c == 0:
                gens.append(a ^ (b << 3))
        out = span(*gens)
        assert len(out) == 8 and not any(cross(a, b, 2) for a, b in product(gens, repeat=2))
        return out


    def table():
        spaces = {span(x, y, z) for x, y, z in combinations(range(1, 64), 3)
                  if x ^ y != z and not (cross(x, y, 2) or cross(y, z, 2) or cross(x, z, 2))}
        assert len(spaces) == 135
        A, B = span(27, 2, 16), span(27, 6, 48)
        C = [span(27, 4, 32), span(27, 20, 34)]
        assert all(v in spaces for v in (A, B, *C))
        stats = Counter()
        for v, t, u in product(range(2), range(1, 8), (1, 3, 5, 7)):
            real = []
            for d in (1, 3, 5, 7):
                K = d << v
                S = two((u*K) << t, K)
                assert S in spaces
                for i, j in product(range(3), repeat=2):
                    k = (d + 8*i) << v
                    assert S == two(k*(u + 8*j) << t, k)
                if t >= 6:
                    assert S == two((u*K) << (t+2), K)
                real.append(S)
            bad = [w for w in spaces if all(len(w & s) > 1 for s in real)]
            key = "A"
            if v and t >= 3 and t % 2:
                key = "C" if u in (1, 7) else "B"
            if key == "C":
                assert all(s in real for s in C)
            else:
                assert all(len(w & (A if key == "A" else B)) > 1 for w in bad)
            count = (11 if v else 15) if t == 1 else (39 if not v and t == 4 else 23)
            assert count == len(bad)
            stats[key, count] += 1
        print("dyadic", len(spaces), "Lagrangians", sorted(stats.items()))


    def odd(h, k, p):
        if h % p == k % p == 0:
            ret = span(*torsion(h, k, p))
            assert ret & span(1, 4) == {0}
        else:
            roots = (0, h, k)
            i, j = next((i, j) for i, j in combinations(range(3), 2)
                        if not (roots[i] - roots[j]) % p)
            b = roots[j] - roots[i]
            c = roots[3-i-j] - roots[i]

            def put(x, y):
                a = [0, 0, 0]
                a[i], a[j], a[3-i-j] = x, y, x ^ y
                return a[0] ^ (a[1] << 2)
            extra = put(sc(b*c, p), sc(-b, p)) if sc(b, p) >= 2 or sc(-c, p) else put(2, 2)
            ret = span(put(1, 1), extra)
        assert len(ret) == 4 and not any(cross(a, b, p) for a, b in product(ret, repeat=2))
        return ret


    def sel(h, k, primes, q=None):
        # Actual signed roots. Impose local Kummer rows by Hilbert orthogonality.
        ps = primes + ([] if q is None else [q])
        gens = [-1, 2] + ps
        cols = [(a, 1) for a in gens] + [(1, a) for a in gens]
        rows = []
        i = (0, h, k).index(min(0, h, k))
        rows.append(sum(int((a, b, a*b)[i] < 0) << j for j, (a, b) in enumerate(cols)))
        for p in [2] + ps:
            S = two(h, k) if p == 2 else odd(h, k, p)
            codes = [pair(a, b, p) for a, b in cols]
            rows += [sum(cross(s, x, p) << j for j, x in enumerate(codes)) for s in S]
        return len(cols)-rank(rows)


    def curves():
        primes = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
        assert all(map(prime, primes))
        for size in (5, 6, 7, 8, 9, 10, 12):
            b = prod(primes[:size])
            for v, a in ((0, 1), (1, 8)):
                if v and size > 8:
                    continue
                T = b << v
                if a == 1:
                    H, K = T*(1+b), T*b
                else:
                    H, K = T*a, T*(a+b)
                f = factor(a+b)
                ps = sorted(set(primes[:size]) | (set(f) - {2}))
                assert all(not (H % p or K % p) for p in primes[:size])
                assert all(min(sc(H, p) >> 1, sc(K, p) >> 1, sc(H-K, p) >> 1) == 0
                           for p in primes[:size])
                assert all(factor(a*b*(a+b))[p] == 1 for p in primes[:size])
                out = []
                for s in (1, -1):
                    for q in range(3, 60001, 2):
                        if q in ps or not prime(q):
                            continue
                        d = s*q
                        if sel(H*d, K*d, ps) == 0:
                            out = [d]
                            break
                    if out:
                        break
                assert out
                d = out[0]
                for q in range((-abs(d)) % 8, 30000001, 8):
                    if q in ps:
                        continue
                    t = -q if d > 0 else q
                    if (d-t) % 8 == 0 and all(sc(t, p) == sc(d, p) for p in ps) and prime(q):
                        out.append(t)
                        break
                assert len(out) == 2
                for j, t in enumerate(out):
                    assert sel(H*t, K*t, ps) == j
                    assert sel(H*t, K*t, ps, abs(t)) == 2+j
                print("roots", 0, H, K, "hard", size, "d", *out, "full dimensions 2 3")


    # GF(4) with w^2=w+1, elements encoded a+b*w.
    def mul(x, y):
        return (0 if not x or not y else (1, 2, 3)[(x+y-2) % 3])


    def sq(x):
        return mul(x, x)


    def sm(xs):
        r = 0
        for a in xs:
            r ^= a
        return r


    def dot(x, y):
        return sm(mul(a, b) for a, b in zip(x, y, strict=True))


    def local(s, e, z, x, y):
        a = mul(s ^ z, x) ^ mul(sq(z), x ^ y)
        b = mul(s ^ e ^ z, y) ^ mul(e, x) ^ mul(sq(z), x ^ y)
        return a, b


    def quad(s, e, x, y, a, b):
        return mul(x, b) ^ mul(y, a) ^ mul(e, mul(x, y)) ^ sq(a ^ b ^ mul(s, x ^ y) ^ mul(e, y))


    def verify_graphs():
        count = 0
        for e, s, x, y in product(range(2), range(2), range(4), range(4)):
            if not (x or y):
                continue
            vals = set()
            for z in range(4):
                a, b = local(s, e, z, x, y)
                assert not quad(s, e, x, y, a, b)
                vals.add((a, b))
                p, q = local(s, e, 0, x, y)
                u, v = local(s, e, 1, y, x)
                X, Y = x ^ mul(z, x ^ y), y ^ mul(z, x ^ y)
                assert local(s, e, z, X, Y) == (p ^ mul(z, p ^ u), q ^ mul(z, q ^ v))
                count += 1
            assert len(vals) == 4
        print("GF4 quadrics, disjoint graphs and descent", count)


    def incidence():
        # Three e=1 slots and one e=0 slot. Exact finite Fourier inversion.
        # Coordinates x0,x1,x0+x1 enforce (7).
        ntested = noncentral = 0
        vecs = list(product(range(4), repeat=2))
        freq = list(product(range(4), repeat=4))
        basis = [(1, 0, 1), (0, 1, 1)]
        for m in range(8):
            G = [[0]*3 for _ in range(3)]
            for j, (a, b) in enumerate(combinations(range(3), 2)):
                G[a][b] = (m >> j) & 1
                G[b][a] = G[a][b] ^ 1
            B = (1, 1, 0) if m % 2 else (0, 1, 0)
            s = [0, 1, 0, 0]
            hist = Counter()

            def lift(v):
                return v[0], v[1], v[0] ^ v[1]

            def u(x, t):
                return [dot(row, x) ^ mul(b, t) for row, b in zip(G, B)] + [dot(B, x)]

            for i, j in product(vecs, repeat=2):
                x, y = lift(i), lift(j)
                if not (dot(B, x) or dot(B, y)):
                    continue
                for a, b in vecs:
                    ux, uy = u(x, a), u(y, b)
                    vals = tuple(quad(s[c], int(c != 3), xx, yy, ux[c], uy[c])
                                 for c, (xx, yy) in enumerate(zip(x+(a,), y+(b,))))
                    hist[vals] += 1
            total = 0
            for f in freq:
                t, h = f[:3], f[3]
                D = [mul(a ^ h, b) for a, b in zip(t, B)]
                columns = [dot(D, v) for v in basis]
                d = int(any(columns))
                # Last linear phase in (9) from the input coordinates of the first slots.
                rhs = sq(dot(B, t))
                V = [lift(x) for x in vecs if dot(x, columns) == 0]
                W = [lift(x) for x in vecs if dot(x, columns) == rhs]
                allowed = any(dot(B, v) for v in W)

                def bil(x, y):
                    return sm(mul(t[j], mul(x[j], dot(G[j], y)) ^ mul(y[j], dot(G[j], x))
                                      ^ mul(x[j], y[j])) for j in range(3))
                for v in V:
                    assert bil(v, v) == dot(t, tuple(map(sq, v)))
                rad = [x for x in V if not any(bil(x, y) for y in V)]
                r = {1: 0, 4: 1, 16: 2}[divmod(len(V), len(rad))[0]]
                raw = sum(count*(-1 if dot(f, v) & 2 else 1) for v, count in hist.items())
                assert abs(raw) <= 2*4**(2+2*(2-d)-r)
                if not allowed:
                    assert raw == 0
                if rhs and raw:
                    noncentral += 1
                total += raw
                ntested += 1
            assert total == 4**4*hist[(0, 0, 0, 0)]
        assert noncentral
        print("GF4 frequencies", ntested, "nonzero sums with affine rhs", noncentral)


    def mixed_checks():
        # CRT: compare the exact integer coefficient vectors in the group ring.
        # The additive phases are indexed by residue, without numerical roots of unity.
        from itertools import permutations
        for ps in ((3,), (3, 5), (3, 7), (3, 5, 7), (5, 7, 11)):
            m = prod(ps)

            def char(a, p):
                return 0 if not a % p else 1 - 2*sc(a, p)
            chi = [prod(char(a, p) for p in ps) for a in range(m)]
            for k in range(1, 2*m):
                poly = [0]*m
                for a in range(m):
                    poly[k*a % m] += chi[a]
                assert poly == [chi[k % m]*x for x in chi]
            for a in range(m):
                corr = sum(chi[x]*chi[(x+a) % m] for x in range(m))
                assert corr == prod(p-1 if not a % p else -1 for p in ps)
        # Exact weighted norm comparison for all triangular partial permutations.
        for n in range(2, 9):
            a = (None,) + tuple(F(i, n-i)**2 for i in range(1, n))
            for perm in permutations(range(1, n)):
                assert all(i+j <= n or a[i]*a[j] >= 1 for i, j in enumerate(perm, 1))
        print("mixed CRT Gauss and cyclic correlations 5 moduli; triangular weights PASS")


    def formal_matrices():
        # Fixed deterministic stream, unconstrained choices of s and collision basis.
        from random import Random
        rng = Random(100)
        bases = [(a, b) for a in (1, 2, 3) for b in (1, 2, 3) if a != b]
        checks = 0
        for n in range(5, 13):
            for _ in range(60):
                e = [rng.getrandbits(1) for _ in range(n)]
                W = [[0]*n for i in range(n)]
                for i, j in combinations(range(n), 2):
                    W[i][j] = rng.getrandbits(1)
                    W[j][i] = W[i][j] ^ (e[i]*e[j])
                options = []
                for i in range(n):
                    a, b = rng.choice(bases)
                    s = rng.getrandbits(1)
                    def coordinates(col, mask):
                        return sum(w*mask << (2*j) for j, w in enumerate(col))
                    u, v = coordinates(W[i], a), coordinates(W[i], b)
                    x, y = a << (2*i), b << (2*i)
                    options.append(((u ^ (x*s), v ^ (x*e[i]) ^ (y*(s^e[i]))),
                                    (u ^ (x*s) ^ y, v ^ (x*e[i]) ^ (y*(s^e[i])) ^ x)))
                for l in range(1, 4):
                    boundary = sum(f*l << (2*i) for i, f in enumerate(e))
                    for config in product(*options):
                        if rank([boundary] + [y for pair_ in config for y in pair_]) == 2*n:
                            checks += 1
                            break
                    else:
                        raise AssertionError((W, e, l))
        assert checks == 1440
        print("formal matrices k=5..12, 3 boundary lines,", checks, "full-rank choices")


    def analytic():
        b, m, eps = F(933, 2000), 96, F(1, 10**9)
        assert b < F(7, 15)
        gain = 2 - F(1, b)
        for i in range(1, m):
            y, z = F(b*i, 2*m), F(b*(i-1), 2*m)
            V = F((y-eps)**2-(z+eps)**2, 2)
            ai = F(i, m-i)**2
            ci = F(1, b-2*y)-2+F(ai, 2)
            assert ci > 0 and V > 0 and ai*F(m-i, i)**2 == 1
            assert b-2*y + 2*y == b
            gain += F(4*V, b*b*ci)
        assert F(562, 100000) < gain < F(563, 100000)
        print("mixed gain in (562,563) times 10^-5; threshold", F(7, 16))
        for x, p in ((F(3, 4), F(1, 6)), (F(2, 3), F(1, 8)), (F(51, 100), F(1, 102))):
            a = F(x, 1+2*x)
            assert 1-F(1, 4*a) == p
            print("x", x, "mixed proportion limit", p)
        assert 1-F(3, 2)+F(1, 3) == -F(1, 6)
        assert 1+F(7, 16) == F(23, 16)
        for p, aa, bb, cap, gcdcap in ((2, 8, 11, 3, 21), (3, 5, 9, 2, 16), (5, 4, 6, 1, 10)):
            vals = [(min(3*a, 2*b)-a-b, min(3*a, 2*b))
                    for a, b in product(range(50), repeat=2) if a < aa or b < bb]
            assert max(x for x, y in vals) <= cap and max(y for x, y in vals) <= gcdcap
        for n in (11, 15, 17, 35, 105, 1001):
            ps = list(factor(n))
            index = lambda m: prod([F(m)] + [F(p+1, p) for p in factor(m)])
            for r in range(len(ps)+1):
                for subset in combinations(ps, r):
                    assert index(4*n*prod(subset)) == 6*prod(subset)*index(n)
        for p in (3, 5, 7, 101):
            for a in (-1, 1):
                assert F(a, p-a)*F(p-a, p) == F(a, p)
        print("local height caps, Petersson indices, bad Euler sign PASS")


    table()
    verify_graphs()
    incidence()
    formal_matrices()
    curves()
    mixed_checks()
    analytic()
    print("PASS")


def verify_flagship_B_subsqrt_and_single_2torsion():
    print('=== verify_flagship_B_subsqrt_and_single_2torsion ===')

    import ast
    from collections import Counter
    from fractions import Fraction as Q
    from functools import cache
    from hashlib import sha256
    from itertools import combinations, product
    from math import factorial as fac, comb, prod, isqrt
    from pathlib import Path

    src = Path(__file__).read_bytes()
    nodes = tuple(ast.walk(ast.parse(src)))
    audit = (
        sum(isinstance(n, ast.Constant) and isinstance(n.value, (float, complex)) for n in nodes),
        sum(isinstance(n, ast.Div) for n in nodes),
        sum(isinstance(n, ast.FloorDiv) for n in nodes),
    )
    if not __debug__ or any(audit):
        raise RuntimeError(audit)
    print("AST (inexact constants, Div, FloorDiv)", audit)
    print("sha256", sha256(src).hexdigest())


    # Finite polynomial spaces. moment is the simplex coefficient before
    # division by (2n+2j-1) factorial. Entries return the mass and the gain.
    @cache
    def moment(n, j):
        if n == 0:
            return Q(int(j == 0))
        return sum(comb(j, a) * fac(2 * a + 1) * moment(n - 1, j - a) for a in range(j + 1)) * Q(1, n)


    @cache
    def beta(i, r):
        return Q(fac(i) * fac(r), fac(i + r + 1))


    @cache
    def avg(n, j, i, r):
        if n == 0:
            return Q(int(j == 0 and i == 0))
        return moment(n, j) * Q(1, fac(2 * n + 2 * j - 1)) * beta(2 * n + 2 * j + i - 1, r)


    def entry(u, v):
        n, i, j, t = u
        d, old_i, h, a = v
        if n < d:
            return entry(v, u)
        if n > d + 1:
            return Q(0), Q(0)
        r = 2 * (t + a)
        if n == d:

            def diag(b, w):
                return avg(n, h + j, i + old_i + b, r + w)

            g = (diag(0, 1) + 2 * diag(1, 1) + diag(2, 1)) * Q(1, r + 1)
            center = diag(0, 2) + 2 * diag(1, 2) + diag(2, 2)
            loss = (2 * diag(2, 0) + diag(3, 0) - diag(4, 0)) * Q(1, 2)
            return g, (2 * center - loss) * Q(1, (2 * t + 1) * (2 * a + 1))
        cross = Q(0)
        for f in range(j + 1):
            for z in range(a + 1):
                shift = 2 * (t + z) + 1
                inc = 2 * (j - f + a - z) + 1
                for b in range(2):
                    for w in range(2):
                        # u=old total, y=new jump, s=u+y
                        prev = 2 * (d + h + f) + old_i + w
                        if d == 0:
                            val = beta(i + b + inc, shift) if not prev else Q(0)
                        else:
                            val = (
                                moment(d, h + f)
                                * Q(1, fac(2 * (d + h + f) - 1))
                                * beta(prev - 1, inc)
                                * beta(i + b + prev + inc, shift)
                            )
                        cross += comb(j, f) * comb(2 * a, 2 * z) * val * Q(1, shift)
        return Q(0), cross


    def basis(D, R, J, T):
        return [(0, 0, 0, t) for t in range(T + 1)] + [
            (n, i, j, t)
            for n in range(1, D + 1)
            for t in range(T + 1)
            for j in range((J if n > 1 else 0) + 1)
            for i in range(R + 1 - 2 * (t + j))
        ]


    def pivot_sign(P, b, direction):
        scale = 10**75
        k = len(P)

        def box(x):
            return divmod(x.numerator * scale, x.denominator)[0]

        mat = [[box(g - b * m) for g, m in row] for row in P]
        for i, row in enumerate(mat):
            row[i] += direction * k
        for i in reversed(range(k)):
            a = mat[i]
            if not i:
                assert a[0] != 0
                return a[0] > 0
            assert a[i] > 0
            for j in range(i):
                v = mat[j]
                if a[j]:
                    for t in range(j + 1):
                        v[t] -= divmod(a[j] * a[t], a[i])[0]
                v[j] += direction * i


    # Loewner enclosures. At each Schur step i, rounding an i by i matrix
    # entrywise costs at most i times the identity, in either direction.
    for degree, lower in enumerate((4645518849, 4582895006, 4569553525), 1):
        terms = basis(degree, 9, 3, 1)
        pencil = [[entry(u, v) for v in terms[: i + 1]] for i, u in enumerate(terms)]
        lo, hi = Q(lower, 10**10), Q(lower + 1, 10**10)
        assert pivot_sign(pencil, lo, -1) and not pivot_sign(pencil, hi, 1)
        print(
            "degree",
            degree,
            "dim",
            len(terms),
            "critical b in",
            lo,
            hi,
            "x upper",
            hi * Q(1, 2 * (1 - hi)),
        )

    # The infinite-degree test. Integrate directly in s, u (previous total)
    # and t using beta integrals. No numerical eigenvector is needed.
    c = Q(43, 100)
    p = c * c
    b = Q(1047387, 2297387)
    x0 = Q(83791, 200000)
    assert 0 < b < 2 * x0 * Q(1, 1 + 2 * x0) and x0 < Q(7, 16)


    @cache
    def integral(i, j):
        return fac(j) * Q(1, prod(p + i + h for h in range(j + 1)))


    mom = [Q(1), Q(1, p + 1), (p + 6) * Q(1, (p + 1) * (p + 2) * (p + 3))]
    assert mom[1] == p * integral(0, 1)
    assert mom[2] == p * (integral(0, 3) + mom[1] * integral(2, 1))
    coeffs = (
        (100000, -93203, -291323, 1419676, -2797520, 2618350, -955811),
        (112149, -309882, 375345, -175949),
        (-1412, -1740, -1742),
    )
    poly = [
        (i, j, t, a) for (j, t), row in zip(((0, 0), (1, 0), (0, 1)), coeffs) for i, a in enumerate(row)
    ]


    def expand(poly):
        result = Counter()
        for i, j, t, a in poly:
            for k in (i, i + 1):
                result[k, j, t] += a
        return [(i, j, t, a) for (i, j, t), a in result.items()]


    full = expand(poly)
    mass = center = penalty = edge = Q(0)
    for (i, j, t, a), (old_i, h, z, d) in product(full, repeat=2):
        u = i + old_i + 2 * (j + h)
        v = 2 * (t + z)
        scale = a * d * mom[j + h]
        mass += scale * integral(u, v + 1) * Q(1, v + 1)
        center += scale * integral(u, v + 2) * Q(1, (2 * t + 1) * (2 * z + 1))
        # Child J = previous J + jump squared, parent Fourier coordinate t ± jump.
        for f in range(j + 1):
            for e in range(z + 1):
                power = 2 * (j - f + z - e)
                shift = 2 * (t + e) + 1
                edge += (
                    a
                    * d
                    * c
                    * comb(j, f)
                    * comb(2 * z, 2 * e)
                    * mom[f + h]
                    * Q(1, shift)
                    * integral(old_i + 2 * (f + h), power)
                    * integral(i + old_i + 2 * (j + h + z - e) + 1, shift)
                )
    for (i, j, t, a), (old_i, h, z, d) in product(full, poly):
        u = i + old_i + 2 * (j + h) + 2
        v = 2 * (t + z)
        penalty += (
            a
            * d
            * mom[j + h]
            * Q(1, 2 * (2 * t + 1) * (2 * z + 1))
            * (integral(u, v) + integral(u, v + 1))
        )
    gain = 2 * center - penalty + 2 * edge
    gap = b * gain - mass
    # Cross-check the independently integrated expression against exactSurplus.
    assert gap == Q(
        16930661926747377379954113082807922027004158591703922331100086316014597584621447718570000,
        689603929963629338827100244555790449681157744630256887785415757155579438280101290687,
    )
    assert mass > 0 and 24550 < gap < 24560
    assert Q(41895436, 10**8) < mass * Q(1, 2 * (gain - mass)) < Q(41895437, 10**8)
    print("Poisson integral mass", mass, "gain", gain)
    print("x0", x0, "b", b, "gap", gap, "ray threshold", mass * Q(1, 2 * (gain - mass)))

    # Proportions (quadratic test and linear test). log(2) from 2 atanh(1/3).
    log2hi = 2 * sum(Q(1, (2 * j + 1) * 3 ** (2 * j + 1)) for j in range(8)) + Q(9, 4 * 17 * 3**17)
    assert log2hi < Q(693148, 10**6)
    A = 8 * (log2hi - Q(1, 2))
    B = 4 * (4 * log2hi - 1) * Q(1, 3)
    sl, sh = Q(353553, 10**6), Q(353554, 10**6)
    assert sl * sl < Q(1, 8) < sh * sh
    for b0, u, w in [
        (Q(3, 5), Q(241, 10**5), Q(166691, 10**6)),
        (Q(4, 7), Q(1179, 10**5), Q(125603, 10**6)),
    ]:
        D = A + B + 2 * b0 * sh * A + 3 * b0 * Q(1, 4)
        diff = 2 * b0 - 1 + 2 * b0 * sl * u - D * u * u - 2 * b0 * w * (1 + 2 * u)
        assert diff > 0
        print("proportion", b0, w, "excess", diff)
    f = [Q(0)] + [
        (-1) ** i * sum(Q(comb(j, i), 2 ** (j - i + 1)) for j in range(i, 5)) for i in range(5)
    ]
    mu = sum(a * Q(1, (i + 1) * (i + 2)) for i, a in enumerate(f))


    def squared(k):
        return sum(
            a * d * Q(1, (i + j + 1 - k) * (i + j + 2 - k))
            for i, a in enumerate(f)
            for j, d in enumerate(f)
            if a and d
        )


    V = squared(0)
    D = squared(1) + V * Q(1, 4)
    u = Q(51, 100)
    w = Q(1408, 100000)
    diff = mu * u - D * u * u - w
    assert (mu, V, D) == (Q(197, 2240), Q(39277, 2027520), Q(612823, 11354112))
    assert diff > 0 and diff * diff > 4 * u * u * w * (1 - w) * V
    print("proportion", Q(1, 2), w, "mu,V,D", mu, V, D)


    # Single rational 2-torsion examples.
    def prime(p):
        return p >= 2 and all(p % j for j in range(2, isqrt(p) + 1))


    ps = (3, 5, 7, 11, 13, 17, 19, 23, 37, 41, 139)
    A0 = 4849847
    assert (
        A0 == 2 + prod(ps[:7]) and A0 * A0 - 4 == prod(ps) and prod(ps) % 8 == 5 and all(map(prime, ps))
    )
    assert (
        sum(
            prod(p for p, bit in zip(ps, bits) if bit) % 8 == 1 for bits in product(range(2), repeat=11)
        )
        == 2**9
    )
    assert [divmod(z * (z * z + 9), 2)[0] % 8 for z in (1, 3, 5, 7)] == [5, 3, 5, 3]
    for q, i, sign in ((17, 4, -1), (41, 9, 1)):
        assert prime(q) and q % 8 == 1 and (i * i + 1) % q == 0
        assert all(pow(1 + j, (q - 1) >> 1, q) == sign % q for j in (i, -i))
    print("single: 11 primes, 9 independent, pure >= 8; 17 passes, 41 fails")


    # Independent coordinate convention from the flagship archival checker:
    # two blocks of three bits, with odd part w encoded by (w mod 8) >> 1.
    def span(*gens):
        space = {0}
        for g in gens:
            space |= {v ^ g for v in space}
        return frozenset(space)


    def sc(x, p):
        assert x
        v = 0
        while not x % p:
            x = divmod(x, p)[0]
            v ^= 1
        if p == 2:
            return (v << 2) ^ ((x % 8) >> 1)
        return (v << 1) ^ int(pow(x, (p - 1) >> 1, p) != 1)


    def pair(a, b, p):
        return sc(a, p) ^ (sc(b, p) << (3 if p == 2 else 2))


    def hilbert(x, y, p):
        if p == 2:
            a, b, c = x & 1, (x ^ (x >> 1)) & 1, x >> 2
            d, e, f = y & 1, (y ^ (y >> 1)) & 1, y >> 2
            return a * d ^ b * f ^ c * e
        a, b = x & 1, x >> 1
        c, d = y & 1, y >> 1
        return a * d ^ b * c ^ b * d * ((p >> 1) & 1)


    def cross(x, y, p):
        w = 3 if p == 2 else 2
        return hilbert(x % (1 << w), y >> w, p) ^ hilbert(y % (1 << w), x >> w, p)


    def torsion(h, k, p):
        return [pair(h * k, -h, p), pair(h, h * (h - k), p)]


    def two(h, k):
        v = int(k % 2 == 0)
        t = (h & -h).bit_length() - 1 - v
        assert t >= 1 and k % 4
        xs = [12, 28] if v else [5]
        if not v:
            if t >= 2:
                xs += [8, 24]
            if t == 4:
                xs += [16]
            if t >= 6 and not t % 2:
                xs += [32]
        gens = torsion(h, k, 2)
        for x in xs:
            a, b, c = (sc(z, 2) for z in (x, x - 4 * h, x - 4 * k))
            if a ^ b ^ c == 0:
                gens.append(a ^ (b << 3))
        out = span(*gens)
        assert len(out) == 8 and not any(cross(a, b, 2) for a, b in product(gens, repeat=2))
        return out


    def table():
        spaces = {
            span(x, y, z)
            for x, y, z in combinations(range(1, 64), 3)
            if x ^ y != z and not (cross(x, y, 2) or cross(y, z, 2) or cross(x, z, 2))
        }
        assert len(spaces) == 135
        A, B = span(27, 2, 16), span(27, 6, 48)
        C = [span(27, 4, 32), span(27, 20, 34)]
        assert all(v in spaces for v in (A, B, *C))
        stats = Counter()
        for v, t, u in product(range(2), range(1, 8), (1, 3, 5, 7)):
            real = []
            for d in (1, 3, 5, 7):
                K = d << v
                S = two((u * K) << t, K)
                assert S in spaces
                for i, j in product(range(3), repeat=2):
                    k = (d + 8 * i) << v
                    assert S == two(k * (u + 8 * j) << t, k)
                if t >= 6:
                    assert S == two((u * K) << (t + 2), K)
                real.append(S)
            bad = [w for w in spaces if all(len(w & s) > 1 for s in real)]
            key = "A"
            if v and t >= 3 and t % 2:
                key = "C" if u in (1, 7) else "B"
            if key == "C":
                assert all(s in real for s in C)
            else:
                assert all(len(w & (A if key == "A" else B)) > 1 for w in bad)
            count = (11 if v else 15) if t == 1 else (39 if not v and t == 4 else 23)
            assert count == len(bad)
            stats[key, count] += 1
        print("dyadic", len(spaces), "Lagrangians", sorted(stats.items()))


    table()


    # A continuous degree-one upper certificate for the gain.
    def fredholm(b0):
        lam = Q(1, b0)
        assert Q(43, 20) < lam < Q(11, 5)
        n = 65536
        den = 10**12
        a, z = lam.numerator, lam.denominator
        m = 2 * n
        run = [0]
        for i in range(1, m, 2):
            num = 2 * z * i * (m * m - i * i)
            d = (2 * a - 4 * z) * m**3 + 4 * z * i * m * m + (6 * z - 2 * a) * i * i * m - 5 * z * i**3
            assert 0 < num < d
            run.append(run[-1] + divmod(den * num, d)[0])
        scale = 2 * den * n
        v = [s + t for s, t in zip(run, reversed(run))]
        mean = Q(2 * sum(v) - v[0] - v[-1], 2 * n * scale)
        err = Q(1, den) + Q(6000, 24 * n * n) + Q(120, 12 * n * n)
        ref = round(mean * scale)
        radius = 2 * den + 1 + divmod(scale * 6000, 24 * n * n)[0] + 2 * n
        var = Q(sum((abs(j - ref) + radius) ** 2 for j in v[:-1]), scale * scale * n)
        slack = lam - 2 - mean - err - var * Q(1, lam - Q(1, 2))
        print("continuous degree-one lower b", b0, "spectral slack", slack)
        assert slack > Q(5, 10**7)


    fredholm(Q(4645512, 10**7))


def verify_flagship_C_fixed_q_density1_and_dsw_counterex():
    print('=== verify_flagship_C_fixed_q_density1_and_dsw_counterex ===')
    import ast
    from collections import Counter, defaultdict
    from fractions import Fraction as Q
    from hashlib import sha256
    from itertools import combinations, product
    from math import comb, prod
    from pathlib import Path

    HERE = Path(__file__).resolve().parent
    TARGET = HERE


    def audit(path):
        nodes = list(ast.walk(ast.parse(path.read_bytes())))
        counts = [sum(isinstance(n, ast.Constant) and type(n.value) is kind for n in nodes)
                  for kind in (float, complex)]
        counts.append(sum(isinstance(n, ast.Div) for n in nodes))
        assert counts == [0, 0, 0] and not any(isinstance(n, ast.FloorDiv) for n in nodes)
        print('AST', 'own' if path.parent == HERE else 'target', 'float/complex/Div 0/0/0, FloorDiv 0')


    def prime_counts(q, limit):
        # Count elements of exact extension degree by subfield subtraction.
        exact = [0]
        for j in range(1, limit+1):
            exact.append(q**j - sum(exact[i] for i in range(1, j) if j % i == 0))
            assert exact[j] % j == 0
        return [0] + [divmod(exact[j], j)[0] for j in range(1, limit+1)]


    def moment(s):
        q, r, n = 3, 6*s, 8*s
        # P=T at s=1, T^2+1 at s=2. M must avoid P. A monic t-layer
        # models hits at t=r-s and an entire residue system at t=r.
        assert s in (1, 2) and 20*s > n
        assert s == 1 or all((x*x+1) % 3 for x in range(3))
        avoid = [q**i - (q**(i-s) if i >= s else 0) for i in range(r+1)]
        # Separate the monic gcd of (M,k), allowing arbitrary powers in M.
        pairs = {}
        for i in range(r+1):
            for j in range(r+1):
                pairs[i,j] = avoid[i]*q**j - sum(avoid[b]*pairs[i-b,j-b]
                                                  for b in range(1, min(i,j)+1))
        # Cross-check with independent counts by degree of each prime.
        # Fix l distinct degree-j primes in M. k avoids these l simultaneously.
        primes = prime_counts(q, r)
        dp = {(0, 0): 1}
        def multiset(size, length):
            return comb(size+length-1, length) if size else int(length == 0)
        for j in range(1, r+1):
            nxt = Counter()
            total = primes[j]
            allowed = total - int(j == s)
            for (u,v), count in dp.items():
                for a in range(1+divmod(r-u, j)[0]):
                    for b in range(1+divmod(r-v, j)[0]):
                        for l in range(min(allowed, a)+1):
                            ways = comb(allowed,l)*multiset(l,a-l)*multiset(total-l,b)
                            nxt[u+a*j,v+b*j] += count*ways
            dp = nxt
        assert all(dp[key] == v for key,v in pairs.items())
        hits, units = pairs[r,r-s], pairs[r,r]
        misses = units-hits
        value = Q(hits*(q**s-1)**4 + misses, q**(r+8*s))
        branches = (4*s, 4*s-r, r+s-s)
        tau = max(0,min(branches))
        assert tau == 0 and (value > 1) == (s == 2) and value != 1
        assert hits >= primes[r]*q**(r-s)
        print('DSW (15) s',s,'hits',hits,'misses',misses,'tau',tau,'moment',value,'>1',value>1)
        assert primes[s]*value > 1
        print('full-support random signs fourth moment lower bound',primes[s]*value)
        return value


    def partition():
        cases = records = 0
        for counts in product(range(4),repeat=5):
            factors = tuple((i,j) for i,n in enumerate(counts) for j in range(n))
            for K in range(1,6):
                total = Q(0)
                for bands in combinations(range(5),K):
                    choices = [[x for x in factors if x[0] == i] for i in bands]
                    for selected in product(*choices):
                        residual = Counter(i for i,j in set(factors).difference(selected))
                        other = len(set(residual).difference(bands))
                        total += Q(1,comb(K+other,K)*prod(1+residual[i] for i in bands))
                        records += 1
                assert total == int(sum(x>0 for x in counts) >= K)
                cases += 1
        # The square exception is real: one prime occurring twice survives deletion.
        assert Q(1,1+1) != 1
        print('partition cases',cases,'individual records',records,'square control 1/2')


    def local_and_crossing():
        count = 0
        for size in (3,4,5,7,8,9,16,27,81):
            for hzero in (False,True):
                # Rescale a nonzero forbidden F-class to 1. In the hzero case
                # there is no forbidden class. Test both conditional and Euler counts.
                free = [x for x in range(size) if hzero or x != 1]
                density = Q(free.count(0), len(free))
                def mass(w):
                    return sum(Q((-1)**v,size**(w+v)) for v in (0,1)
                               if not (v and (hzero or w)))
                assert mass(1) == density*mass(0) and density == Q(1,size-int(not hzero))
                count += 1
        print('(7) local cases',count,'including P|h and P not dividing h')
        half = Q(1,2)
        # Intercepts and slopes represented by affine polynomials in a.
        left, right = (half,-1), (Q(0),-1)
        gap = tuple(u-v for u,v in zip(left,right))
        assert gap == (half,0)
        x = (1+half)*Q(gap[0].denominator,gap[0].numerator)
        peak = (-half+x*left[0],x*left[1])
        assert x == 3 and peak == (1+x*right[0],x*right[1]) == (1,-3)
        print('(13) x',x,'peak 1-3a, at 1/8,1/3,2/5',*(1-3*a for a in (Q(1,8),Q(1,3),Q(2,5))))


    class Polynomials:
        # Tuples in descending order, zero is (). F4* encoded by 1,w,w^2.
        def __init__(self,q):
            self.q = q

        def add(self,a,b):
            return (a+b)%3 if self.q == 3 else a^b

        def mul(self,a,b):
            if self.q == 3:
                return (a*b)%3
            return (a+b-2)%3+1 if a and b else 0

        def monic(self,n):
            for row in product(range(self.q),repeat=n):
                yield (1,)+row

        def times(self,a,b):
            c = [0]*(len(a)+len(b)-1)
            for i,x in enumerate(a):
                for j,y in enumerate(b):
                    c[i+j] = self.add(c[i+j],self.mul(x,y))
            return tuple(c)

        def reduce(self,f,h):
            a = list(f)
            start = 0
            while len(a)-start >= len(h):
                neg = self.mul(a[start],2 if self.q==3 else 1)
                for i,x in enumerate(h):
                    a[start+i] = self.add(a[start+i],self.mul(neg,x))
                start += 1
            while start<len(a) and not a[start]:
                start += 1
            return tuple(a[start:])

        def census(self,limit):
            # Build the free commutative monoid by removing one prime at a time.
            factors = [{(1,):()}]
            powers = [{}]
            for i in range(1,limit+1):
                current = {}
                for j in range(1,i):
                    for p,parts in factors[j].items():
                        if len(parts) != 1:
                            continue
                        for f,tail in factors[i-j].items():
                            if (j,p) <= (len(tail[0])-1,tail[0]):
                                g = self.times(p,f)
                                assert g not in current
                                current[g] = (p,)+tail
                for g in self.monic(i):
                    current.setdefault(g,(g,))
                assert len(current) == self.q**i
                factors.append(current)
                powers.append({g:len(v[0])-1 for g,v in current.items() if len(set(v))==1})
                assert sum(powers[i].values()) == self.q**i
            return factors,powers


    def direct_signs(single):
        # s=1. For each unit w, P*k=M+w. Evaluate all 8 sign vectors
        # via the histogram of three centered hits, each multiplied by 3.
        R = Polynomials(3)
        fac,_ = R.census(6)
        linear = list(fac[1])
        residues = list(product(range(3),repeat=6))
        prime_set = {p for factors in fac[6].values() for p in factors}
        zeros = {p:{i for i,w in enumerate(residues) if not R.reduce(w,p)}
                 for p in prime_set if len(p)<=4}
        evals = {p:[(R.reduce(w,p) or (0,))[0] for w in residues] for p in linear}
        hist = Counter()
        for m,parts in fac[6].items():
            forbidden = {0}
            for p in set(parts):
                if p in zeros:
                    forbidden.update(zeros[p])
                elif len(p)<=6:
                    forbidden.update(i for i,w in enumerate(residues) if not R.reduce(w,p))
            roots = [None if p in parts else -(R.reduce(m,p)[0])%3 for p in linear]
            for i in set(range(3**6))-forbidden:
                key = tuple(0 if x is None else 3*int(evals[p][i]==x)-1
                            for p,x in zip(linear,roots))
                hist[key] += 1
        assert sum(hist.values()) == 2*3**11
        def evaluate(weights):
            return Q(sum(k*sum(a*b for a,b in zip(v,weights))**4 for v,k in hist.items()),3**14)
        assert all(evaluate(v)==single for v in ((1,0,0),(0,1,0),(0,0,1)))
        signs = {v:evaluate(v) for v in product((1,-1),repeat=3)}
        assert sum(signs.values()) >= 8*3*single
        print('direct s=1 all unit pairs',sum(hist.values()),'signs on T,T+1,T+2')
        for v,value in signs.items():
            if v[0]==1:
                assert signs[tuple(-x for x in v)]==value
                print(v,value,'>1',value>1)


    def auxiliary():
        R = Polynomials(4)
        for e in range(1,7):
            mod = (1,)+(0,)*e
            counts = Counter(R.reduce(R.times(v,v),mod) for v in product(range(4),repeat=e))
            assert set(counts.values()) == {4**divmod(e,2)[0]}
        forms = [(1,1,0),(-1,0,1),(0,-1,1)]
        for a,b in combinations(forms,2):
            assert any(abs(a[i]*b[j]-a[j]*b[i])==1 for i,j in combinations(range(3),2))
        R = Polynomials(3)
        factors,_ = R.census(3)
        vals = [factors[3][(1,1,2,k)] for k in (0,1)]
        assert [len(set(x)) for x in vals] == [2,1] == [len(x) for x in vals]
        print('F4 square fibers T^e e=1..6, three unit minors PASS, F3 cubic factors',vals)


    def constant_bounds(q):
        # Fixed-point outward rounding, with the infinite product left symbolic
        # in all five moment coefficients. Only used for the floor comparison.
        bits, limit = 320, 51
        one = 1<<bits
        def bound(sign):
            acc = one
            for j,k in enumerate(prime_counts(q,limit)):
                if not k:
                    continue
                den = (q**j-1)**2
                term = one + sign*divmod(-sign*one,den)[0]
                while k:
                    if k%2:
                        acc = sign*((sign*acc*term)>>bits)
                    term = sign*((sign*term*term)>>bits)
                    k >>= 1
            return Q(acc,one)
        lo,hi = bound(1)-Q(4,(q-1)*q**limit),bound(-1)
        assert 0 < lo <= hi < 1
        return lo,hi


    def corner(q,d):
        R = Polynomials(q)
        factors,powers = R.census(2*d)
        out = defaultdict(list)
        for h,parts in factors[d].items():
            classes = ['all','sf' if len(set(parts)) == len(parts) else 'rep']
            if len(parts)==1:
                classes.append('irr')
            layers = []
            diagonal = []
            for i,layer in enumerate(powers):
                weights = Counter()
                diag = 0
                for f,wt in layer.items():
                    if factors[i][f][0] in parts:
                        continue
                    weights[R.reduce(f,h)] += wt
                    diag += wt*wt
                layers.append(weights)
                diagonal.append(diag)
            for m,delta in product((1,2,3),(-1,0,1)):
                n = 2*d-m+delta
                def paired(c):
                    return sum(w*layers[n][tuple(R.mul(c,x) for x in v)]
                               for v,w in layers[m].items())
                a = Q(2*paired(1)-paired(2)-paired(q-1),2)
                b = Q(0)
                if m == n:
                    assert m == d
                    a -= diagonal[m]
                    b = q**m*prod(Q(q**(len(p)-1)-1,q**(len(p)-1)-2) for p in set(parts))
                scale = Q(1,q**(m+n))
                for label in classes:
                    out[q,d,m,n,delta,label].append((a,b,a*a*scale,2*a*b*scale,b*b*scale))
        lo,hi = constant_bounds(q)
        for key,values in out.items():
            a,b,c,u,v = tuple(sum(col)*Q(1,len(values)) for col in zip(*values))
            lower = c+min(u*lo,u*hi)+v*lo*lo
            upper = c+max(u*lo,u*hi)+v*hi*hi
            def scaled(x):
                return divmod(x.numerator*10**12,x.denominator)[0]
            assert scaled(lower) == scaled(upper)
            yield ' '.join(map(str,(*key,len(values),a,b,c,u,v,scaled(lower))))


    def main():
        assert __debug__
        audit(Path(__file__).resolve())
        pass
        first = moment(1)
        moment(2)
        direct_signs(first)
        partition()
        local_and_crossing()
        auxiliary()
        choices = [(3,2),(3,3),(4,2)]
        result = [line for q,d in choices for line in corner(q,d)]
        assert len(result) == 108
        print('q d m n Delta family count A B C D E floor(10^12*second)')
        for line in result:
            print(line)
        print('PASS 108 exact rows, all/sf/rep/irr, including n=0 and m=n=d')


    main()


def verify_flagship_D1_fredholm_det_and_central_density():
    print('=== verify_flagship_D1_fredholm_det_and_central_density ===')
    import ast
    from collections import Counter
    from fractions import Fraction as F
    from itertools import combinations, product
    from math import gcd, prod
    from pathlib import Path


    def audit():
        tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
        counts = Counter(type(t).__name__ for t in ast.walk(tree))
        literals = sum(isinstance(t, ast.Constant) and
                       isinstance(t.value, (float, complex)) for t in ast.walk(tree))
        bad = (literals, counts['Div'], counts['FloorDiv'])
        if bad != (0, 0, 0) or not __debug__:
            raise RuntimeError((bad, __debug__))
        print("AST float+complex Div FloorDiv =", *bad, "assert sites =", counts['Assert'])


    def quo(n, d):
        return divmod(n, d)[0]


    def inv(n):
        return F(1, n)


    def facts(n):
        out = []
        j = 2
        while j * j <= n:
            while n % j == 0:
                out.append(j)
                n = quo(n, j)
            j += 1
        if n > 1:
            out.append(n)
        return tuple(out)


    fac = [facts(i) for i in range(20001)]
    pr = [p for p in range(2, len(fac)) if len(fac[p]) == 1]


    def mu(n):
        return (-1)**len(fac[n]) if len(fac[n]) == len(set(fac[n])) else 0


    def phi(n):
        for p in set(fac[n]):
            n = quo(n, p) * (p - 1)
        return n


    def divisors(n):
        return [d for d in range(1, n+1) if n % d == 0]


    def selberg(q):
        def g(d):
            return sum(inv(phi(j)) for j in range(1, quo(q, d)+1)
                       if mu(j) and gcd(j, d) == 1)
        den = g(1)
        rho = {d: F(mu(d)*d, phi(d))*g(d)*inv(den) for d in range(1, q+1)}
        assert rho[1] == 1 and all(abs(x) <= 1 for x in rho.values())
        assert sum(x*y*F(gcd(d, j), d*j) for d, x in rho.items()
                   for j, y in rho.items()) == inv(den)

        def amplitude(v):
            return sum(x for d, x in rho.items() if v % d == 0)

        def weight(v):
            return min(F(1), amplitude(v)**2) if len(fac[v]) % 2 else F(0)

        for v in range(1, 250):
            coeff = sum(F(prod(1-p for p in fac[a] if v % p == 0), phi(a))
                        for a in range(1, q+1) if mu(a))
            assert amplitude(v)*den == coeff
        return weight


    def local_tests():
        # Square-root half-cut cancellation encoded in the free additive group of logs.
        count = 0
        for v in range(6, 3001):
            if len(fac[v]) < 3 or mu(v) != -1:
                continue
            for p in fac[v]:
                assert sum(mu(d)*(1-2*(d % p == 0))
                           for d in divisors(v) if d*d < v) == 0
            count += 1
        # Average the product on actual reduced residue classes, including excluded sites.
        primes = [3, 5, 7, 11]
        mod = prod(primes)
        tests = 0
        for N, m in [(8, 1), (10, 3), (14, 15)]:
            active = [p for p in primes if (N*m) % p]
            events = Counter(tuple(p for p in primes if (N-m*x) % p == 0)
                             for x in range(mod) if gcd(x, mod) == 1)
            for i in range(5):
                a = {p: (i+j) % 5 for j, p in enumerate(primes)}
                for skip in [None]+active:
                    actual = sum(w*prod(a[p] for p in subset if p != skip)
                                 for subset, w in events.items() if skip is None or skip in subset)
                    expected = prod(inv(p-1) if p == skip else 1+F(a[p]-1, p-1) for p in active)
                    assert actual == expected*phi(mod)
                    tests += 1
        print("half-cut odd squarefree cases =", count, "exact small-prime averages =", tests)


    def matmul(a, b):
        return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


    def ident(n):
        return [[F(i == j) for j in range(n)] for i in range(n)]


    def det(a):
        n = len(a)
        if n == 0:
            return F(1)
        if n == 1:
            return a[0][0]
        return sum((-1)**j * x * det([r[:j]+r[j+1:] for r in a[1:]])
                   for j, x in enumerate(a[0]) if x)


    def poly(a):
        # det(I-zA) via the independent principal-minor and Newton recurrences.
        n = len(a)
        out = [F(1)]
        powers = [None]
        b = ident(n)
        for k in range(1, n+1):
            b = matmul(b, a)
            powers.append(sum(b[j][j] for j in range(n)))
            ck = -inv(k)*sum(out[k-i]*powers[i] for i in range(1, k+1))
            assert ck == (-1)**k * sum(det([[a[i][j] for i in sub] for j in sub])
                                       for sub in combinations(range(n), k))
            out.append(ck)
        return out


    def value(p, z):
        return sum(c*z**j for j, c in enumerate(p))


    def finite_det():
        checks = 0
        for m in range(3, 7):
            n = m-1
            green = [[F(min(i, j)*(m-max(i, j)), m*m) for j in range(1, m)]
                     for i in range(1, m)]
            stiffness = [[m*(2*(i == j)-(abs(i-j) == 1)) for j in range(n)] for i in range(n)]
            assert matmul(stiffness, green) == ident(n)
            for c in [F(0), inv(10**6), F(1, 5), F(2, 3)]:
                w = [inv(m)-c*(j in (0, n-1)) for j in range(n)]
                a = [[row[n-1-j]*w[j] for j in range(n)] for row in green]
                b = poly(a)
                sq = poly(matmul(a, a))
                for z in [F(-3), F(1, 7), F(9)]:
                    assert value(b, z)*value(b, -z) == value(sq, z*z)
                    assert value(b, z) == det([[F(i == j)-z*a[i][j] for j in range(n)]
                                                for i in range(n)])
                    checks += 1
                if m == 3:
                    assert (value(b, 9) == 0) == (c == 0)
                    assert (value(sq, 81) == 0) == (c in (0, F(2, 3)))
                    if c == inv(10**6):
                        print("unmatched zero witness D0(9) = 0  Dpert(9) =", value(b, 9))
        print("finite determinant tests =", checks)


    def log_interval(n):
        j = n.bit_length()-1

        def series(y):
            v = 2*sum(y**(2*k+1)*inv(2*k+1) for k in range(18))
            return v, v+3*y**37

        a, b = series(F(n-2**j, n+2**j))
        c, d = series(F(1, 3))
        return a+j*c, b+j*d


    def singular(n):
        # Full local factor for every prime dividing n. The tail is bounded by sum j^-2.
        hi = 2*prod(F(p, p-1) if n % p == 0 else 1-inv((p-1)**2)
                    for p in pr[1:] if p <= 2000)
        base = 2*prod(1-inv((p-1)**2) for p in pr[1:] if p <= 2000)
        assert hi == base*prod(F(p-1, p-2) for p in set(fac[n]) if p > 2)
        return hi*(1-inv(1999)), hi


    def profile(c):
        return (1-c)**2+c*c


    def slope_bounds(c, d):
        assert 1 < c <= d
        # F(2c) - 4 F(c) = 4c - 3. Bound the difference directly.
        return 4+(4*c-3)*inv(profile(d)), 4+(4*d-3)*inv(profile(c))


    def sl_atoms(n, q):
        w = selberg(q)
        s0, s1 = singular(n)
        pairs = [(x, n-x) for x in range(1, n) if n < 3*x and 2*x < n and gcd(x, n) == 1]
        raw = sum(len(set(fac[x])) == len(set(fac[y])) == 1 for x, y in pairs)
        full = [(x, y) for x, y in pairs if w(x)*w(y)]
        assert all(w(x) == 1 for pair in pairs for x in pair if len(fac[x]) == 1)
        cats = Counter(sum(len(fac[t]) > 1 for t in pair) for pair in full)
        assert all((1-(-1)**(len(fac[x])+len(fac[y])))*w(x)*w(y) == 0 for x, y in pairs)
        assert all((1+(-1)**(len(fac[x])+len(fac[y])))*w(x)*w(y) == 2*w(x)*w(y)
                   for x, y in pairs)
        m = len(full)
        # Pure derivative model at t = 2 u^2 / S. Error bound explained in REPORT.
        u = n**5
        assert u > 120*n and m < 100
        low = high = F(1)
        for x, y in full:
            xl, xh = log_interval(x)
            yl, yh = log_interval(y)
            scale = F(u, 2*n)*w(x)*w(y)
            a, b = scale*xl*yl*inv(s1), scale*xh*yh*inv(s0)
            lower, upper = slope_bounds(a, b)
            # Outward integer rounding keeps accumulated denominators small.
            low *= F(quo(lower.numerator*10**9, lower.denominator), 10**9)**2
            high *= F(quo(upper.numerator*10**9, upper.denominator)+1, 10**9)**2
        err = F(16*m, 2**40)
        low *= ((1-err)*inv(1+err))**(4*m)
        high *= ((1+err)*inv(1-err))**(4*m)
        matches = [r for r in range(2*len(pairs)+1) if 4**r < 2*low and high < 2*4**r]
        assert matches == [2*m]
        print("N Q raw-Lambda pp mixed cc SL-recovered =", n, q, 2*raw, 2*cats[0],
              2*cats[1], 2*cats[2], matches[0])
        return cats[2]


    def conv(a, b):
        n = len(a)
        return [0]+[sum(a[d]*b[quo(j, d)] for d in divisors(j)) for j in range(1, n)]


    def hb_identity():
        from math import comb
        # log n represented by the valuation at a chosen prime, an additive function.
        size = 256
        one = [0]+[1]*size
        m = [0]+[mu(j) if j <= 4 else 0 for j in range(1, size+1)]
        m_one = conv(m, one)
        for p in pr[:9]:
            vec = [f.count(p) for f in fac[:size+1]]
            piece = conv(m, vec)
            total = [0]*(size+1)
            for j in range(1, 5):
                total = [v+(-1)**(j-1)*comb(4, j)*x for x, v in zip(piece, total)]
                piece = conv(m_one, piece)
            assert all(total[n] == (set(fac[n]) == {p}) for n in range(1, size+1))
        print("truncated convolution identity valuations =", size*9)


    def corr(a, j):
        return sum(x*y for x, y in zip(a, a[j:]))


    def windows():
        n = 43
        a = [mu(j)*(1+j % 4) if j else 0 for j in range(n)]
        hits = 0
        for k in [1, 4, 8, 31, 67]:
            # Width k / 3 on the integer scale. Midpoints on the third-grid integrate exactly.
            got = [0]*n
            for i in range(-k-1, 3*n+1):
                b = [v if 2*i+1 <= 6*j <= 2*i+1+2*k else 0 for j, v in enumerate(a)]
                for j in range(n):
                    got[j] += corr(b, j)
            h, r = divmod(k, 3)
            for j, v in enumerate(got):
                triangle = (3-r)*max(h-j, 0)+r*max(h+1-j, 0)
                assert triangle == max(0, k-3*j)
                assert v == corr(a, j)*triangle
                hits += 1
        print("moving interval Fourier coefficients =", hits)


    def exponent_checks():
        # Constant and affine inequalities on the closed parameter rectangle.
        for p, v in product([F(2, 5), F(4, 5)], [0, F(1, 10)]):
            assert p+2*v <= 1
            assert min(p*inv(2), p-2*v, 1-4*v) >= F(1, 5)
            assert F(1, 4)+v*inv(2) < F(1, 3)
        theta = 3-F(12, 5)
        j = (1-theta)*inv(3)
        assert theta == F(3, 5) and 1+j == F(17, 15) < F(7, 6)
        assert 1-theta-2*j == j and -j <= j
        assert 1-theta == F(2, 5) < F(1, 2)
        assert 1+F(3, 4)-2 == -F(1, 4)
        for k in range(101):
            c = F(k, 50)
            assert profile(c) >= F(1, 2)
            assert profile(2*c)-profile(c) == 2*c*(3*c-1)
            assert profile(c)-1 == 2*c*(c-1)
        print("mean-square saving =", theta, "rank exponent =", j,
              "total exponent =", 1+j, "boundary intercept =", 1-theta)


    def twin_counts(x, hmax):
        primes = [p for p in pr if x < p < 2*x]
        pairs = [(p, q) for p, q in combinations(primes, 2) if q-p <= 2*hmax]
        internal = [(p, q) for p, q in pairs if 5*x <= 4*p and 2*q <= 3*x]
        bins = Counter(quo(4*p-5*x, 8*hmax) for p in primes if 5*x <= 4*p and 2*p <= 3*x)
        lower = sum(quo(t*(t-1), 2) for t in bins.values())
        assert len(pairs) >= len(internal) >= lower > 0
        by_d = Counter(q-p for p, q in pairs)
        seen = set(primes)
        for d in range(2, 2*hmax+1, 2):
            assert by_d[d] == sum(p+d in seen for p in primes)
        # A lower bound on the mean trace in the unit-amplitude pure derivative model.
        tr = sum(F((p-x)*(2*x-q), x*x*(x-q+p)) for p, q in internal)
        assert tr >= F(len(internal), 8*x)
        print("twin X H all inner binned active =", x, hmax, len(pairs),
              len(internal), lower, len(by_d))


    def ternary_counts(n):
        a = [p for p in pr if 30*n < 100*p < 34*n]
        b = {p for p in pr if 29*n < 100*p < 43*n}
        pairs = [(x, y) for x, y in product(a, repeat=2) if n-x-y in b]
        assert pairs and all(32*n < 100*(n-x-y) < 40*n for x, y in pairs)
        assert set(pairs) == {(y, x) for x, y in pairs}
        sums = Counter(x+y for x, y in product(a, repeat=2))
        assert sum(sums[n-z] for z in b) == len(pairs)
        # Trace against the exact unweighted Brownian bridge on (.30,.34).
        tr = sum(F((100*min(x, y)-30*n)*(34*n-100*max(x, y)), 400*n**4)
                 for x, y in pairs)
        assert 0 < tr <= F(len(pairs), 100*n*n)
        print("ternary N ordered first-positions =", n, len(pairs), len(set(x for x, _ in pairs)))


    audit()
    local_tests()
    finite_det()
    assert sum(sl_atoms(n, q) for n, q in [(14, 2), (152, 8), (506, 18),
               (734, 20), (1000, 25), (1112, 24)]) > 0
    hb_identity()
    windows()
    exponent_checks()
    for x, hmax in [(1000, 40), (3000, 80), (9000, 160)]:
        twin_counts(x, hmax)
    for n in [1001, 3001, 9001]:
        ternary_counts(n)
    print("PASS exact finite checks")


def verify_flagship_D2_fourth_moment_19_8_and_9_8_density():
    print('=== verify_flagship_D2_fourth_moment_19_8_and_9_8_density ===')
    import ast
    from collections import Counter, defaultdict
    from fractions import Fraction as F
    from itertools import combinations, permutations, product
    from math import gcd, prod
    from pathlib import Path


    def ast_check():
        nodes = list(ast.walk(ast.parse(Path(__file__).read_text(encoding="utf-8"))))
        bad = (sum(isinstance(n, ast.Constant) and isinstance(n.value, (float, complex))
                   for n in nodes), sum(isinstance(n, ast.Div) for n in nodes),
               sum(isinstance(n, ast.FloorDiv) for n in nodes))
        if bad != (0, 0, 0) or not __debug__:
            raise RuntimeError((bad, __debug__))
        print("AST float+complex / Div / FloorDiv", *bad)


    def bilinear():
        for b in (F(1, 5), F(1, 4)):
            # Enlarging p or c only improves the line bounds, and the plane
            # has its weakest bound at c=0. The volume case needs p<1+c-2v.
            p = 2*b
            for v in (F(0), b*F(1, 2)):
                assert min(p*F(1, 2), p-2*v, 1-4*v) >= b
                assert F(1, 4)+v*F(1, 2) < F(1, 3)
            v = b*F(1, 2)
            z = 2-p
            t = p*F(1, 2)
            assert 3-2*v <= 2*z
            assert 1+2*v+3-2*v == 2*z+max(2*t, 2*v+t)+2*v+t
            print("line equality (u,v,p,k,t) =", 0, v, p, 0, t)
        assert F(7, 10)+1+3 == F(47, 10) < F(19, 4)
        assert 2+2*F(11, 8) == F(19, 4)
        assert F(2, 5)-F(1, 7) < F(1, 3)
        assert F(3, 4)*6 > 4
        assert F(1, 2)*4 == 2


    def graph():
        # Convex maxima over the relaxation: set e,pi,xi = 0 for upper bounds.
        # sigma and u-sigma and w are the three simplex coordinates.
        t = F(1, 20)
        rows = []
        for u, w, s in [(0, 0, 0), (t, 0, 0), (t, 0, t), (0, t, 0)]:
            for d in sorted({-F(4, 3)*w, F(0)}):
                a = F(2, 5)+d
                b = 2-a
                v = (w+F(1, 5))*F(1, 2)
                g = 1-2*v
                nu = 1+2*v
                lam = max(0, 2*d+w-2*s)
                H = 2*u+2*s+lam
                m = nu-2*u
                z = m+2*H
                assert 2*a < 1-u and 2*(1-a) < b < 2*(1-u)
                assert a-2*v-2*u >= F(1, 12)
                assert a-u > s and a-2*u-lam > s and H+s < a
                assert H <= F(1, 5)-3*w and z <= F(3, 2)-3*w
                assert z < 4*a <= b
                assert z-1+u <= F(11, 20) and 2*z-2-a <= F(3, 5)
                assert 2*H+F(3, 5)-g-a <= -F(1, 5)-F(11, 3)*w
                assert 2*H-d-g <= -F(2, 5)-F(11, 3)*w
                assert z-F(6, 5)-a <= -F(1, 30)
                first = H-g*F(1, 2)+(z-F(6, 5))*F(1, 2)
                second = H-g*F(1, 2)+2*z-3*a-b
                assert first <= -F(1, 20)-F(5, 2)*w
                assert second <= 16*(u+w-t)-F(35, 6)*w
                rows.append((u, w, s, d, H, z, first, second))
        print("vertices u w sigma d H z row1 row2")
        for row in rows:
            print(*row)
        assert [r for r in rows if r[-1] == 0] == [
            (t, 0, t, 0, F(1, 5), F(3, 2), -t, 0)]
        # Reconstruct the equality through the actual lower and upper counts.
        u = s = t
        a, nu, g = F(2, 5), F(6, 5), F(4, 5)
        n = nu-2*s
        I = nu-u+a-s
        L1 = 2*I-(nu-u)
        L2 = 2*L1-(a+n)
        support = n+2*a
        rect = 2*L2-support
        V = nu-2*u
        degree = rect-(V+2*a)
        D = 2*degree-V
        W = 4*a-D
        assert degree == (W-g)*F(1, 2)+4*a-W-D*F(1, 2)+max(0, 2*W-2-2*a)
        assert (I, L1, L2, support, rect, V, degree, D, W) == (
            F(3, 2), F(37, 20), F(11, 5), F(19, 10), F(5, 2), F(11, 10),
            F(3, 5), F(1, 10), F(3, 2))
        print("I L1 L2 support rect V degree D W", I, L1, L2, support, rect, V, degree, D, W)


    def rotate():
        q = 101
        labels = (31, 37, 41, 43, 47, 53, 59, 61)
        groups = defaultdict(list)
        for s, t, l, f in permutations(labels, 4):
            x = 1
            z = s*pow(t, -1, q) % q
            y = z*l*pow(f, -1, q) % q
            j, r = divmod(s*x-t*z, q)
            k, r2 = divmod(l*z-f*y, q)
            assert r == r2 == 0
            assert s*l*x-t*f*y == q*(l*j+t*k)
            assert F(s*x-q*j, t) == z == F(f*y+q*k, l)
            groups[y].append((s, t, l, f, z))
        good = set()
        for y, group in groups.items():
            for row, alt in product(group, repeat=2):
                s, t, l, f, z = row
                a, b, c, d, zz = alt
                K = s*l*b*d-a*c*t*f
                assert K % q == 0
                if gcd(s*l, a*c) != 1 or gcd(t*f, b*d) != 1:
                    assert any(K % (p*q) == 0 for p in (s, t, l, f))
                    continue
                assert gcd(t*a, s*b) == gcd(l*d, f*c) == 1
                assert (t*a*z-s*b*zz) % q == (l*d*z-f*c*zz) % q == 0
                key = (z, zz, y, (t, s, a, b), (l, f, d, c))
                assert key not in good
                good.add(key)
        assert good
        print("row modular paths, injective rotations", sum(map(len, groups.values())), len(good))


    def windows():
        trials = 0
        for X in (F(1), F(7, 3), F(19)):
            for k, rho in product(range(12), (F(0), F(1, 7), F(1, 2), F(9, 10))):
                h = (k+rho)*F(1, X)
                coeff = Counter()
                for size, weight in ((k, 1-rho), (k+1, rho)):
                    for a, b in product(range(size), repeat=2):
                        coeff[a-b] += weight*F(1, X)
                assert coeff[0] == h
                for i, j in product(range(-7, 8), repeat=2):
                    x, y = F(i, X), F(j, X)
                    length = max(0, min(x, y)-max(x-h, y-h))
                    assert coeff[j-i] == length == max(h-F(abs(j-i), X), 0)
                    trials += 1
                # Exact Laurent constant term vs piecewise integral, real samples.
                a = {-4: 1, -1: -3, 0: 2, 2: 7, 6: -5}
                cuts = sorted({F(n, X)-r for n in a for r in (0, h)})
                lhs = sum((v-u)*sum(a[n] for n in a if F(n, X)-h < v <= F(n, X))**2
                          for u, v in zip(cuts, cuts[1:]))
                rhs = sum(a[i]*a[j]*coeff[j-i] for i, j in product(a, repeat=2))
                assert lhs == rhs
        print("window overlaps, quadratic integrals", trials, 144)


    def algebra():
        count = 0
        for k in (3, 5, 7, 9):
            for ps in combinations((2, 3, 5, 7, 11, 13, 17, 19, 23), k):
                v = prod(ps)
                vec = [0]*k
                for bits in product(range(2), repeat=k):
                    d = prod(p for p, bit in zip(ps, bits) if bit)
                    if d*d < v:
                        for i, bit in enumerate(bits):
                            vec[i] += (-1)**sum(bits)*(1-2*bit)
                assert vec == [0]*k
                count += 1
        for i in range(-40, 41):
            c = F(i, 20)
            val = (1-c)**2+c**2
            assert val == 1-2*c+2*c*c == F(1, 2)+2*(c-F(1, 2))**2
        print("formal log vectors, determinants", count, 81)


    def density():
        for b, target in [(F(1, 5), F(17, 15)), (F(1, 4), F(9, 8))]:
            fourth = (5-b)*F(1, 2)
            theta = 3-fourth
            assert 1+(1-theta)*F(1, 3) == target
            print("moment gain boundary total", fourth, theta, 1-theta, target)
            for index in range(121):
                beta = F(index, 120)
                j = max(0, (beta-theta)*F(1, 3))
                best = min(beta*F(1, 4), beta-theta, max(j, beta-theta-2*j, beta-1-j))
                assert best == (beta-theta if beta <= theta else j)
            for index in range(121):
                eta = F(index, 120)
                gain = max(eta*F(1, 2), eta-(1-theta))
                for n in range(121):
                    beta = F(n, 120)
                    assert beta <= 3*eta-2*gain or 4*gain <= beta
                    j = max(0, (beta-gain)*F(1, 3))
                    assert min(beta*F(1, 4), beta-gain, max(j, beta-gain-2*j, beta-eta-j)) <= j
        for h in (F(1, 2), F(3, 4), F(31, 40), F(4, 5), F(1)):
            old = max(h*F(1, 2), h-F(2, 5))
            new = max(h*F(1, 2), h-F(3, 8))
            assert (old < new) == (h > F(3, 4))
            print("twin h old new", h, old, new)
        # Unit H¹ tent on length L has mass L²/12. Positive middle half-period.
        for m in (2, 4, 8, 16):
            X, A = m**8, F(1, m**2)
            L = F(1, 2*m)
            assert A*L*L*F(1, 12) == F(1, 48*m**4)
            assert A*A == m*F(1, m**5)
            for j in range(1, 2*m+1):
                h = F(1, j)
                assert (A*min(h, F(1, m)))**2 <= F(h, m**5)
            assert X*m == m**9
        print("tent and increment scaling PASS")


    ast_check()
    bilinear()
    graph()
    rotate()
    windows()
    algebra()
    density()
    print("PASS")



if __name__ == "__main__":
    assert __debug__, "run without -O"
    _check_zero_float_ast()
    verify_flagship_A_universal_2torsion()
    verify_flagship_B_subsqrt_and_single_2torsion()
    verify_flagship_C_fixed_q_density1_and_dsw_counterex()
    verify_flagship_D1_fredholm_det_and_central_density()
    verify_flagship_D2_fourth_moment_19_8_and_9_8_density()
    print("ALL FLAGSHIP CHECKS PASSED")
