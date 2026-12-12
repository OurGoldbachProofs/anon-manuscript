"""Exact finite checks for polynomial progressions. Run with python3 -B.

The census reports integer numerators with common denominator N*M.
No random choices, floating point approximations or external data are used.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial, isqrt, prod

if not __debug__:
    raise RuntimeError("Assertions are required. Disable Python optimization.")


def degree(a, b):
    return max(i for i in range(len(a)) if a[i] != b[i])


def shifts():
    """Check which base changes preserve distinct positive degrees."""
    # coefficients in ascending order, including constant
    zero, y, square, cube, twice, mix = (
        (0, 0, 0, 0),
        (0, 1, 0, 0),
        (0, 0, 1, 0),
        (0, 0, 0, 1),
        (0, 0, 2, 0),
        (0, 1, 1, 0),
    )
    for family, expected in [
        ([zero, square], [0, 1]),
        ([zero, y, square], [0, 1]),
        ([zero, square, cube], [0, 1]),
        ([zero, y, square, cube], [0, 1]),
        ([zero, square, twice], []),
        ([zero, square, mix], [1, 2]),
    ]:
        good = []
        print("coefficients", family)
        D = max(degree(a, zero) for a in family[1:])
        for j, a in enumerate(family):
            ds = [degree(a, b) for b in family if a != b]
            unique = len(set(ds)) == len(ds)
            if unique:
                good.append(j)
            print(" base", j, "degrees", ds, "distinct", unique, "all_D", min(ds) == D)
        assert good == expected


def geometry():
    """Check rebasing, including repeated top coefficients and content primes."""
    zero = (0, 0, 0, 0)
    pool = [(0, *a) for a in product((-1, 0, 1), repeat=3) if any(a)]
    families = admissible = full = 0
    for k in range(1, 5):
        for tail in combinations(pool, k):
            family = (zero, *tail)
            families += 1
            D = max(degree(a, zero) for a in tail)
            bases = []
            for a in family:
                ds = [degree(a, b) for b in family if b != a]
                unique = sum(b[D] == a[D] for b in family) == 1
                assert (min(ds) == D) == unique
                full += unique
                if len(set(ds)) == k:
                    bases.append(a)
            if bases:
                admissible += 1
                assert len(bases) == 2
                for target in family:
                    base = next(a for a in bases if a != target)
                    assert (degree(target, base) == D) == all(
                        degree(target, b) == D for b in family if b != target
                    )
    print(
        "cubic grid: families, admissible families, full slots",
        families,
        admissible,
        full,
    )
    for p in (2, 3, 5, 7, 11):
        for a, b in ((1, 2), (0, 5)):
            roots = sum((a * y * y + b * y) % p == 0 for y in range(p))
            pairs = sum(
                x == 0 and (x + a * y * y + b * y) % p == 0
                for x, y in product(range(p), repeat=2)
            )
            assert pairs == roots
            D = 2 if a else 1
            if a % p or b % p:
                assert abs(roots - 1) <= D
            else:
                assert roots == p
            print("quadratic,linear,p,roots,cov", a, b, p, roots, F(roots - 1, p * p))


def cubes():
    """Compare oriented integer cubes to cyclic cubes with zero extension."""
    for s in (2, 3):
        interval = range(1, 6)
        R = 4 * len(interval) + 1
        vertices = tuple(product((0, 1), repeat=s))

        def count(steps, modulus):
            mass = signed = 0
            for x in interval:
                for h in product(steps, repeat=s):
                    sign = 1
                    for mask in vertices:
                        v = x + sum(a * b for a, b in zip(mask, h))
                        if modulus:
                            v %= modulus
                        if v not in interval:
                            break
                        if v in (2, 5):
                            sign = -sign
                    else:
                        mass += 1
                        signed += sign
            return mass, signed

        counts = count(range(1 - len(interval), len(interval)), None)
        assert counts == count(range(R), R)
        print("order, modulus, cube count, signed numerator", s, R, *counts)


def signed_domain():
    """Tail rows for (0, y, -2y^2), with the conditional periodic error."""
    N = 997
    M = isqrt(N)
    points = [
        (x, y)
        for x, y in product(range(1, N + 1), range(1, M + 1))
        if min(x, x + y, x - 2 * y * y) >= 1
    ]
    lengths = [max(0, N - 2 * y * y) for y in range(1, M + 1)]
    assert sum(lengths) == len(points)
    variation = sum(abs(a - b) for a, b in zip(lengths, lengths[1:]))
    assert variation <= N
    for q in (2, 3, 5, 6, 10, 15):
        hist = Counter((x % q, y % q) for x, y in points)
        # L1 discrepancy controls all complex contractions on the residue square.
        error = sum(
            abs(F(hist[t], len(points)) - F(1, q * q))
            for t in product(range(q), repeat=2)
        )
        assert error * len(points) <= 2 * q * (M + lengths[-1] + variation)
        print("signed N,M,valid,q,L1", N, M, len(points), q, error)


def local():
    """Compare the divisibility covariance with a direct root count."""
    cov = [F(0)] * 3
    print("p | pairs 01,02,12 in (0,y,y^2), pair 02 also gives (0,y^2)")
    print(
        "Each entry is (joint count out of p^2, number of roots, covariance); independent count=1"
    )
    for p in range(2, 501):
        if any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            continue
        count = [0] * 3
        for y in range(p):
            for x in range(p):
                a, b, c = x == 0, (x + y) % p == 0, (x + y * y) % p == 0
                count[0] += a and b
                count[1] += a and c
                count[2] += b and c
        roots = [
            sum(v % p == 0 for v in row)
            for row in (
                [y for y in range(p)],
                [y * y for y in range(p)],
                [y * y - y for y in range(p)],
            )
        ]
        assert count == roots == [1, 1, 2]
        print(p, end=" ")
        for j, n in enumerate(count):
            c = F(n - 1, p * p)
            cov[j] += c
            print(f"({n},{roots[j]},{c})", end=" " if j < 2 else "")
        print()
    print("covariance sums", *cov)
    for p in [2, 3, 5, 7]:
        q = p * p
        count = sum(bool(x and (x + y * y) % q) for x, y in product(range(q), repeat=2))
        assert count == q * q - 2 * q + p
        print("squarefree pair local", p, F(count, q * q))


def budgets():
    """Check the CRT and Bernstein exponents without logarithm rounding."""
    # Exact rational exponents of N. The coefficient allowance includes TV constants.
    for D, r in product([1, 2, 3, 5, 10], [1, 2, 7, 16, 127]):
        z = F(1, 10 * D * r)
        q = 2 * r * z
        assert q == F(1, 5 * D)
        discrepancy = 2 * q - F(1, D)
        assert discrepancy == -F(3, 5 * D)
        assert discrepancy + F(1, 10 * D) == -F(1, 2 * D)
        assert all(2 * a * z - F(1, D) <= discrepancy for a in range(1, 2 * r + 1))
        print(
            "D r exponents(z,q,TV*tuples,budgeted)",
            D,
            r,
            z,
            q,
            discrepancy,
            discrepancy + F(1, 10 * D),
        )
    # In units of L. For T,log L <= L^eps.  Include the volume T^h.
    for h in [2, 3, 4, 8, 32]:
        eps = F(1, 24 * (h + 3))
        assert (h + 3) * eps - F(1, 2) == -F(11, 24)
        assert (h + 2) * eps - 1 < -F(1, 3)
        assert 2 * eps - F(1, 8) < 0
        print(
            "dimension eps volume_error_exp T^2/r_exp",
            h,
            eps,
            -F(11, 24),
            2 * eps - F(1, 8),
        )
        for r in [1, 8, 64, 256]:
            # V<=2h^2 T^2; B=hT/sqrt(L).  Divide integrated tails by (2r)! and T^(2r).
            L = r**8
            remainder = (
                2 * F((8 * h * h) ** r * factorial(r), factorial(2 * r))
                + 2 * F(16 * h * h, L) ** r
            )
            assert remainder <= 4 * F(16 * h * h, r) ** r


def crt_moments():
    """Compare complete and incomplete periods, allowing repeated primes."""
    primes = [2, 3, 5]
    N, M = 997, isqrt(997)

    def score(x, y, p):
        return sum(
            c * (p * int(n % p == 0) - 1) * (30 // p)
            for c, n in zip((1, -2, 3), (x, x + y, x + y * y))
        )

    def law(p):
        return Counter(score(x, y, p) for x, y in product(range(p), repeat=2))

    joint = Counter({0: 1})
    for p in primes:
        new = Counter()
        for a, n in joint.items():
            for b, m in law(p).items():
                new[a + b] += n * m
        joint = new

    def actual(n, m):
        return Counter(
            sum(score(x, y, p) for p in primes)
            for x, y in product(range(1, n + 1), range(1, m + 1))
        )

    Q = prod(primes)
    assert joint == actual(Q, Q)
    finite = actual(N, M)
    for a in range(1, 7):

        def moment(hist):
            return F(sum(v**a * c for v, c in hist.items()), sum(hist.values()) * 30**a)

        diff = abs(moment(finite) - moment(joint))
        bound = sum(
            2 * 6**a * prod(set(t)) * (F(1, N) + F(1, M))
            for t in product(primes, repeat=a)
        )
        assert diff <= bound
        print(
            "CRT moment degree, finite, independent, abs_diff",
            a,
            moment(finite),
            moment(joint),
            diff,
        )


def census():
    """Count all Omega cells, projected pairs, signs and product sums."""
    limit = 200000
    big_omega = [0] * (limit + 1)
    for p in range(2, limit + 1):
        if big_omega[p] == 0:
            power = p
            while power <= limit:
                for i in range(power, limit + 1, power):
                    big_omega[i] += 1
                power *= p

    def trial(n):
        a, d = 0, 2
        while d * d <= n:
            while n % d == 0:
                n //= d
                a += 1
            d += 1
        return a + int(n > 1)

    assert all(trial(n) == big_omega[n] for n in range(1, limit + 1))
    B = max(big_omega) + 1
    first = [a * B * B for a in big_omega]
    middle = [a * B for a in big_omega]
    for N in (100, 1000, 10000, 100000):
        M = isqrt(N)
        total = N * M
        hist = [0] * B**3
        for y in range(1, M + 1):
            yy = y * y
            for x in range(1, N + 1):
                hist[first[x] + middle[x + y] + big_omega[x + yy]] += 1
        triples = Counter(
            {(i // (B * B), i // B % B, i % B): n for i, n in enumerate(hist) if n}
        )
        pairs = Counter()
        for (a, b, c), n in triples.items():
            pairs[a, c] += n
        if N <= 1000:
            assert triples == Counter(
                (trial(x), trial(x + y), trial(x + y * y))
                for x, y in product(range(1, N + 1), range(1, M + 1))
            )
        print("N M total", N, M, total)
        for k, dist in [(2, pairs), (3, triples)]:
            signs = Counter()
            corr = 0
            for t, n in dist.items():
                signs["".join("+-"[v % 2] for v in t)] += n
                corr += n * (-1) ** sum(t)
            assert len(signs) == 2**k and sum(signs.values()) == total
            assert sum(n * (-1) ** s.count("-") for s, n in signs.items()) == corr
            assert sum(n * t[0] for t, n in dist.items()) == M * sum(
                big_omega[1 : N + 1]
            )
            if N == 100000:
                assert total == 31600000
                assert (corr, len(dist)) == {2: (856, 275), 3: (-1270, 2776)}[k]
            print(
                "dimension",
                k,
                "lambda numerator",
                corr,
                "mean",
                F(corr, total),
                "sign counts",
                sorted(signs.items()),
            )
            print(
                "Omega joint nonzero cells (tuple=count), all omitted cells zero",
                len(dist),
            )
            for t, n in sorted(dist.items()):
                print(",".join(map(str, t)) + "=" + str(n))


if __name__ == "__main__":
    shifts()
    geometry()
    cubes()
    signed_domain()
    local()
    budgets()
    crt_moments()
    census()
    print("PASS")
