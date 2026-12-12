"""Exact integer tests first. All printed real statistics are numerical diagnostics."""
from decimal import Decimal as D, getcontext
from math import factorial, gcd, isqrt, lcm, prod

# Fixed precision, ordering and rounding, including the quadrature.
getcontext().prec = 52
pi = D("3.1415926535897932384626433832795028841971693993751058")


def cosine(x):
    # |x| <= pi. Generate higher harmonics separately by recurrence.
    term = result = D(1)
    for i in range(1, 41):
        term *= -x*x/((2*i-1)*(2*i))
        result += term
    return result


def finite_checks():
    # A direct truncated product for eta(3z)^2 eta(9z)^2.
    limit = 600
    coeff = [0, 1] + [0]*(limit-1)
    for step in (3, 9):
        for k in range(step, limit, step):
            for _ in range(2):
                for n in range(limit, k-1, -1):
                    coeff[n] -= coeff[n-k]
    assert coeff[4] == -2 and coeff[7] == -1
    assert all(n % 3 == 1 for n, v in enumerate(coeff) if v)
    print("CM27 eta product through 600: support 1 mod 3 PASS")

    # Exhaust one complete period, including incompatible pairs.
    cases = 0
    for h in (-6, -1, 1, 3, 12):
        for d in range(1, 41):
            for e in range(1, 41):
                count = sum((n+h) % e == 0 for n in range(d, lcm(d, e)+1, d))
                assert count == int(h % gcd(d, e) == 0), (h, d, e)
                cases += 1
    print(f"CRT complete-period counts: {cases} PASS")

    # The q-part can exceed q and is determined uniquely.
    for q in range(1, 61):
        for m in range(1, 501):
            unit = m
            while (div := gcd(q, unit)) > 1:
                unit //= div
            e = m//unit
            assert gcd(unit, q) == 1 and pow(q, 10, e) == 0
            if (q, m) == (6, 320):
                assert e == 64
    print("saturated q-part: 30000 PASS (q=6, m=320, e=64)")


def delta(limit):
    # Jacobi: Delta/q=J^8. Compare J (J^8)'=8 J' J^8.
    terms = [(i*(i+1)//2, (-1)**i*(2*i+1))
             for i in range(1, isqrt(2*limit)+1)]
    tau = [0, 1]
    for n in range(1, limit):
        total = 0
        for t, coeff in terms:
            if t > n:
                break
            total += coeff*(9*t-n)*tau[n+1-t]
        val, rem = divmod(total, n)
        assert rem == 0
        tau.append(val)
    assert tau[1:7] == [1, -24, 252, -1472, 4830, -6048]
    return tau


def tables(limit, tau):
    spf = list(range(limit+1))
    for p in range(2, isqrt(limit)+1):
        if spf[p] == p:
            for i in range(p*p, limit+1, p):
                if spf[i] == i:
                    spf[i] = p
    mu, liouville, sym = ([0]+[1]*limit for _ in range(3))
    primes = []
    for n in range(2, limit+1):
        p = spf[n]
        q = n//p
        mu[n] = -mu[q] if q % p else 0
        liouville[n] = -liouville[q]
        if n == p:
            primes.append(p)
            # Integral roots alpha^2, p^11, beta^2. No square correction here.
            r = p**11
            t = tau[p]**2-r
            a, b, c = 1, 0, 0
            k = p
            while k <= limit:
                a, b, c = t*a-r*t*b+r**3*c, a, b
                sym[k] = a
                k *= p
        else:
            m = q
            while m % p == 0:
                m //= p
            if m > 1:
                sym[n] = sym[m]*sym[n//m]
        assert tau[n] == tau[p]*tau[q] - (p**11*tau[q//p] if q % p == 0 else 0)
    return primes, mu, liouville, sym


def check_convolution(bound, tau, mu, sym):
    # All arrays hold the numerator in units of n^(-11).
    one_sym = [0]*(bound+1)
    for m in range(1, bound+1):
        for k in range(1, bound//m+1):
            one_sym[k*m] += k**11*sym[m]
    corrected = [0]*(bound+1)
    for d in range(1, isqrt(bound)+1):
        for m in range(1, bound//(d*d)+1):
            corrected[m*d*d] += mu[d]*d**22*one_sym[m]
    for n in range(1, bound+1):
        assert corrected[n] == tau[n]**2, n
    wrong = [n for n in range(1, bound+1) if one_sym[n] != corrected[n]]
    assert wrong[0] == 4 and one_sym[4]-corrected[4] == 4**11
    print('exact tau^2 = 1 * Sym2 * h_sq, 1..%d PASS, mismatches=0' % bound)
    print('without h_sq mismatches=%d first=4 excess=1 (normalized)' % len(wrong))


def density(tau, modes, steps):
    # Petersson norm, x in [0,1/2], y from sqrt(1-x^2) to infinity.
    # Integrate y^10 exp(-u*y) analytically, x by composite Simpson.
    def integrand(x):
        y = (1-x*x).sqrt()
        harmonics = [D(1), cosine(2*pi*x)]
        for _ in range(2, modes):
            harmonics.append(2*harmonics[1]*harmonics[-1]-harmonics[-2])
        terms = []
        for m in range(1, modes+1):
            for n in range(1, m+1):
                u = 2*pi*(m+n)
                v = u*y
                poly = D(1)
                for j in range(10, 0, -1):
                    poly = 1+v*poly/j
                integral = (-v).exp()*factorial(10)*poly/u**11
                terms.append(tau[m]*tau[n]*integral *
                             (1 if m == n else 2*harmonics[m-n]))
        return sum(terms)
    norm = sum(integrand(D(i)/(2*steps))*(1 if i in (0, steps) else 2+2*(i % 2))
                for i in range(steps+1))/(3*steps)
    return norm*3/pi*(4*pi)**12/factorial(11)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled")
    finite_checks()
    nmax = 50000
    tau = delta(nmax+1)
    primes, mu, liouville, sym = tables(nmax+1, tau)
    check_convolution(nmax, tau, mu, sym)
    c = density(tau, 12, 512)
    assert abs(c-density(tau, 9, 256)) < D("1e-10")
    a = 3*D(3).sqrt()/(2*pi)
    F = [0]+[D(tau[n]**2)/n**11 for n in range(1, nmax+2)]
    A = [0]+[D(sym[n])/n**11 for n in range(1, nmax+1)]
    print(f"numerical c_Delta={c:.12f} (Petersson quadrature) a_Sym2={a:.12f}")
    print('X     sum(F)/X       sum|A|    sum|A|/(X*log(X)^(a-1))    sum A(n)mu(n+1)')
    sizes = (1000, 5000, 10000, 25000, nmax)
    for x in sizes:
        mass = sum(map(abs, A[1:x+1]))
        signed = sum(A[i]*mu[i+1] for i in range(1, x+1))
        ratio = mass/(x*D(x).ln()**(a-1))
        print(f"{x:5d} {sum(F[1:x+1])/x:12.8f} {mass:14.6f} {ratio:16.8f} {signed:22.8f}")
    # D_p=(1-D(1)/p) sum F(p^j)/p^j = (1+u)/((1-u)^2+(4-F(p))*u)
    smooth = [1]*(nmax+1)
    last = 1
    for w in (2, 5, 13, 31, 97):
        for p in primes:
            if p > w:
                break
            if p <= last:
                continue
            power = p
            while power <= nmax:
                for n in range(power, nmax+1, power):
                    smooth[n] *= p
                power *= p
        last = w
        scale = c*prod(((1-D(1)/p)**2+(4-F[p])/p)/(1+D(1)/p) for p in primes if p <= w)
        model = [0]+[scale*F[m] for m in smooth[1:]]
        print(f"w={w} conditional_rough_mean={scale:.12f}")
        print('X     g              true           model      (true-model)/X')
        for x in sizes:
            for name, g in [('1', [1]*(x+2)), ('mu', mu), ('Liouville', liouville), ('Delta^2', F)]:
                real, approx = (sum(v[i]*g[i+1] for i in range(1, x+1)) for v in (F, model))
                print(f"{x:5d} {name:9s} {real:14.6f} {approx:14.6f} {(real-approx)/x:+15.9f}")


if __name__ == '__main__':
    main()
