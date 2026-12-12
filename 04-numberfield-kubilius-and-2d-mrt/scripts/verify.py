"""Integer certificates and separately labelled floating diagnostics. Run with -B."""
from math import atan2, cos, fsum, gcd, isqrt, lcm, log, pi, sin
from collections import Counter
from fractions import Fraction
from cmath import exp
from itertools import combinations

def disk(X):
    r = isqrt(X)
    for x in range(-r, r+1):
        b = isqrt(X-x*x)
        for y in range(-b, b+1):
            if x or y:
                yield x, y

def omega_table(n):
    # Remove one Gaussian prime at a time. Inert rational primes cost p^2.
    spf = list(range(n+1))
    for p in range(2, isqrt(n)+1):
        if spf[p] == p:
            for j in range(p*p, n+1, p):
                if spf[j] == j:
                    spf[j] = p
    a = [0]*(n+1)
    for j in range(2, n+1):
        p = spf[j]
        d = p*p if p % 4 == 3 else p
        a[j] = -1 if j % d or a[j//d] < 0 else a[j//d]+1
    return a

S = 1 << 80

def mul(u, v):
    x, y = u
    a, b = v
    return (x*a-y*b)//S, (x*b+y*a)//S

def fourth(d, y):
    a, b = d*d-y*y, 2*d*y
    den = a*a+b*b
    return (a*a-b*b)*S//den, (2*a*b)*S//den

def fixed_powers(v, indices):
    powers = [v]
    for _ in range(max(indices).bit_length()-1):
        powers.append(mul(powers[-1], powers[-1]))
    for k in indices:
        z = (S, 0)
        while k:
            z = mul(z, powers[(k & -k).bit_length()-1])
            k &= k-1
        yield z[0]

def run_disk(X):
    R = isqrt(X)
    tab = omega_table((R+2)**2)
    ks = [1] + [max(1,round(f*X**0.5/4)) for f in (.25, .5, 1, 2, 4, 8, 16)]
    assert max(ks) <= 1024
    total = [0]*len(ks)
    counts = Counter()
    signs = Counter()
    logs = []
    for x,y in disk(X):
        if y < 0 or (x,y) == (-1,0):
            continue
        n = x*x+y*y
        m = n+2*x+1
        assert min(tab[n],tab[m]) >= 0
        mult = 1+(y>0)
        counts[tab[m]-tab[n]] += mult
        signs[(tab[n]%2,tab[m]%2)] += mult
        logs.extend([log(n/m)]*mult)
        d = n+x
        assert d*d+y*y == n*m
        for j,t in enumerate(fixed_powers(fourth(d,y), ks)):
            total[j] += mult*t
    N = sum(counts.values())
    assert N == len(logs) == sum(1 for _ in disk(X))-1
    L = sum((-1 if k%2 else 1)*v for k,v in counts.items())
    print(f'X={X} pairs={N} signs(++,+-,-+,--)={tuple(signs[i,j] for i in range(2) for j in range(2))}')
    print(f'lambda_sum={L} lambda_mean={L/N:.8f} EPS={counts[0]} fraction={counts[0]/N:.8f} full_LLTheuristic={1/(2*(pi*log(log(X)))**0.5):.8f}')
    print('m   m/sqrtX    certified_floor(1e9*ReMean)   ReMean    ReRadial(t=m/2)')
    for k,t in zip(ks,total):
        # u^k has error <= (1+4/S)^k-1 <= 8k/S, including input rounding.
        q = (t-8*k*N)*10**9//(N*S)
        assert q == (t+8*k*N)*10**9//(N*S)
        radial = fsum(cos(2*k*v) for v in logs)/N
        print(f'{4*k:4} {4*k/X**0.5:10.6f} {q:13} {t/(N*S):14.9f} {radial:14.9f}')
    assert total[0] > N*S*9//10

def norm(z):
    a,b=z
    return a*a+b*b

def divides(z,p):
    x,y=z
    a,b=p
    return (x*a+y*b)%norm(p)==0 and (y*a-x*b)%norm(p)==0

def graph():
    # Exact finite compression of sum (1_{p|z}-1/Np)(T_p+T_{-p}).
    P = [(1,2),(2,1),(2,3),(3,2),(1,4),(4,1)]
    D = lcm(*(norm(p) for p in P))
    sites = list(disk(36))
    idx = {z:i for i,z in enumerate(sites)}
    n=len(sites)
    print('graph disk=36 excluding zero, vertices',n,'labels',P)
    for centered in (False,True):
        A = [[0]*n for _ in sites]
        for i,z in enumerate(sites):
            for a,b in P:
                j = idx.get((z[0]+a,z[1]+b))
                if j is not None:
                    p=(a,b)
                    assert divides(z,p) == divides(sites[j],p)
                    w = int(divides(z,p))*D-int(centered)*(D//norm(p))
                    A[i][j]=A[j][i]=w
        row = max(sum(map(abs,r)) for r in A)
        frob = sum(x*x for r in A for x in r)
        B = A
        for _ in range(4):
            B = [[sum(x*y for x,y in zip(u,v)) for v in B] for u in B]
        tr = sum(B[i][i] for i in range(n))
        # spectral radius in [(tr/n)^1/16, tr^1/16] / D
        lo = int((tr/n)**(1/16)*10000/D)-1
        hi = min(int(tr**(1/16)*10000/D)+1, row*10000//D+1)
        assert (lo*D)**16*n <= tr*10000**16
        assert (hi*D)**16 >= tr*10000**16 or hi*D >= row*10000
        print(f'centered={centered} denom={D} row_max_num={row} frob2_num={frob} tr16_num={tr} norm_in=[{lo}/10000,{hi}/10000]')
    full = list(disk(50000))
    print('overlap on punctured disk X=50000, label-index pair count predicted')
    for (i,p),(j,q) in combinations(enumerate(P),2):
        actual=sum(divides(z,p) and divides(z,q) for z in full)
        d=norm(p)*norm(q)
        assert actual == sum(1 for _ in disk(50000//d))
        print(i,j,actual,f'{len(full)/d:.2f}')
    for k in (1,2,3,4,5,6,12,24):
        # Eigenvalue of the average of the rotations on mode 4k.
        val=fsum(cos(4*k*atan2(b,a)) for a,b in P)/len(P)
        assert abs(fsum(sin(4*k*atan2(b,a)) for a,b in P)) < 1e-12
        print(f'rotation m={4*k:3} eigen={val:.8f}')
    # Dilation walk on F_19[i]^*: circulant after taking discrete log.
    p=19
    def times(z,w):
        a,b=z
        c,d=w
        return ((a*c-b*d)%p,(a*d+b*c)%p)
    for g in disk(100):
        z=(1,0)
        table={}
        while z not in table:
            table[z]=len(table)
            z=times(z,g)
        if len(table)==p*p-1:
            break
    N=p*p-1
    assert len(table)==N
    for labels in (P[:2],P[:4],P):
        a=[table[z] for z in labels]
        spec=[fsum(cos(2*pi*k*j/N) for j in a)/len(a) for k in range(1,N)]
        print('symmetric dilation on F361*, logs',a,'gcd',gcd(N,*a),'nonconstant_norm',f'{max(map(abs,spec)):.9f}')

def pitfalls():
    x,y=1,0
    for k in range(1,21):
        x,y=x+2*y,x+y
        assert x*x-2*y*y==(-1)**k
    print('Z[sqrt2] unit (1+sqrt2)^20',x,y,'norm',x*x-2*y*y)
    # Z[sqrt(-5)] ideal P=(2,1+sqrt(-5)); determinants of the P^2 generators
    gens=[(4,0),(2,2),(-4,2)]
    index=gcd(*(a*d-b*c for (a,b),(c,d) in combinations(gens,2)))
    assert index==4 and all(a%2==b%2==0 for a,b in gens)
    assert all(x*x+5*y*y!=2 for x in range(-1,2) for y in range(-1,2))
    print('Z[sqrt(-5)] N(P)=2 by parity, norm-2 elements=0, index(P^2)=',index)
    for p in (5,13,17,29):
        leg=lambda a: (pow(a,(p-1)//2,p)+1)%p-1
        assert leg(-1)==1 and sum(leg(j)*leg(j+1) for j in range(p))==-1
        print('split quadratic complete shifted sum',p,-1)




def local_digits():
    # p=2, modulus 8, eta=8. Verify the full histogram of capped
    # residual valuations through four further digits, including u=0.
    def valuation(u, p, cap):
        k = 0
        while k < cap and u % p == 0:
            u //= p
            k += 1
        return k

    for p, b, depth in [(2, 3, 4), (3, 2, 3), (5, 1, 3)]:
        a = p**b
        actual = Counter((valuation(a*u, p, b+depth),
                          valuation(a*(u+1), p, b+depth)) for u in range(p**depth))
        predicted = Counter({(b, b): (p-2)*p**(depth-1)})
        for k in range(1, depth+1):
            mass = 1 if k == depth else (p-1)*p**(depth-k-1)
            predicted[b, b+k] = predicted[b+k, b] = mass
        assert actual == predicted
        print('digits p,b,depth', p, b, depth, 'hist', sorted(actual.items()))


def short_cells(R, Y):
    X = R*R
    om = omega_table(4*X)
    K = R//Y
    cells = Counter()
    weights = Counter()
    disk_sum = 0
    pairs = 0
    for x, y in disk(X):
        n = x*x+y*y
        assert om[n] >= 0
        sign = (-1)**om[n]
        disk_sum += sign
        pairs += 1
        if 4*n < X or n >= X:
            continue
        # Unique rotation into x>0, y>=0. Split the quadrant into
        # two half-open octants and bin the smaller/larger slope.
        q = 0
        while x <= 0 or y < 0:
            x, y = y, -x
            q += 1
        angular = K*y//x if y < x else 2*K-(K*x+y-1)//y
        key = (isqrt(n)//Y, q, angular)
        cells[key] += 1
        weights[key] += sign
    assert len(cells) == 4*K*K
    # Exact point-weighted variance about the punctured-disk mean.
    count = sum(cells.values())
    var = sum(Fraction((pairs*weights[c]-disk_sum*n)**2, n)
              for c,n in cells.items())/(count*pairs*pairs)
    assert 0 <= var <= 4
    print('polar R,Y,cells,n,mean', R, Y, len(cells), count, Fraction(disk_sum,pairs),
          'variance', var, 'approx', f'{float(var):.9f}')

    # For a square of integral side, the lattice contents are constant
    # for almost every center in each unit cell of the center grid.
    # Restrict to the inscribed square of centers [-R/2,R/2)^2.
    # Nonzero multiples k*(1+3i)/127 have exact denominator 127.
    p = 127
    # Finite comparison only: min_{0<Nq<=16} dist(gamma, Z[i]/q)^2.
    def residue(t):
        return (t+p//2) % p - p//2
    nearest = min(Fraction(residue(a-3*b)**2 + residue(3*a+b)**2,
                           p*p*(a*a+b*b)) for a,b in disk(16))
    assert nearest == Fraction(10,p*p) > Fraction(1,100**2)
    zero = trace = boxes = 0
    single = []
    roots = [exp(2j*pi*j/p) for j in range(p)]
    for a in range(-R//2, R//2):
        for b in range(-R//2, R//2):
            row = Counter()
            for x in range(a-Y//2+1, a+Y//2+1):
                for y in range(b-Y//2+1, b+Y//2+1):
                    if x or y:
                        row[(x-3*y)%p] += (-1)**om[x*x+y*y]
            dc = sum(row.values())**2
            tr = p*sum(v*v for v in row.values())-dc
            assert tr >= 0
            vals = [abs(sum(v*roots[(j*k)%p] for j,v in row.items()))**2
                    for k in (range(1,p) if boxes == 0 else (1,))]
            if boxes == 0:
                assert abs(fsum(vals)-tr) < 1e-7
            single.append(vals[0])
            zero += dc
            trace += tr
            boxes += 1
    den = boxes*Y**4
    assert boxes == X and zero <= den and trace <= den*(p-1)
    print('axis R,Y,boxes', R, Y, boxes, 'arc_gap2', nearest, 'E2(0)', Fraction(zero,den),
          'E2(nonzero k avg)', Fraction(trace,(p-1)*den),
          'E2(k=1 float)', f'{fsum(single)/den:.9f}')


def hybrid(Z, M, T):
    om = omega_table(2*Z)
    data = [(atan2(y,x), log((x*x+y*y)/Z), (-1)**om[x*x+y*y])
            for x,y in disk(2*Z) if x>0 and y>=0 and x*x+y*y>=Z]
    # Integrate t analytically after expanding, evaluate in binary64.
    def entry(u,v):
        a,b,s = u
        c,d,r = v
        t = T*(b-d)
        radial = 2*T*(sin(t)/t if t else 1)
        angular = 1+2*fsum(cos(4*k*(a-c)) for k in range(1,M+1))
        return r*s*radial*angular
    integral = fsum(entry(u,v) for u in data for v in data)
    # Independent composite Simpson quadrature of the original sum.
    steps = 512
    def integrand(t):
        return fsum(abs(sum(s*exp(1j*(4*k*a+t*b)) for a,b,s in data))**2
                    for k in range(-M,M+1))
    quad = fsum((1 if j in (0,steps) else 2+2*(j%2))*integrand(T*(2*j/steps-1))
                for j in range(steps+1))*2*T/(3*steps)
    assert abs(quad-integral) < 1e-7*max(1,integral)
    budget = (M+Z**.5)*(T+Z**.5)*len(data)
    print('hybrid float Z,M,T,n,MT', Z,M,T,len(data),M*T,
          'integral',f'{integral:.6f}', 'ratio',f'{integral/budget:.8f}')


if __name__ == '__main__':
    for X in (2500,10000,50000):
        run_disk(X)
    graph()
    pitfalls()
    print('Additional checks: local digits, polar cells, additive phases, hybrid mean')
    local_digits()
    for R,Y in [(32,4),(64,8),(64,16)]:
        short_cells(R,Y)
    for Z,M,T in [(64,4,4),(144,8,8),(256,12,12)]:
        hybrid(Z,M,T)
    print('PASS')
