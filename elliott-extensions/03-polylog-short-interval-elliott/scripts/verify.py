"""Finite identities and examples for the paper. Run with Python 3.13, assertions enabled."""
from math import comb, cos, exp, fsum, gcd, isqrt, log, pi, prod, sqrt
from fractions import Fraction as F
from decimal import Decimal as D, getcontext
from itertools import product, combinations
from collections import Counter, defaultdict
getcontext().prec = 155
if not __debug__:
    raise RuntimeError("Checks require assertions. Omit -O and PYTHONOPTIMIZE.")

N = 400000
spf = list(range(N+1))
for p in range(2, isqrt(N)+1):
    if spf[p] == p:
        for i in range(p*p,N+1,p):
            if spf[i] == i:
                spf[i] = p
primes = [i for i in range(2,N+1) if spf[i] == i]
def prime(n):
    assert 1 < n <= N*N
    return all(n % p for p in primes if p*p <= n)
def omega(n, band):
    return sum(n%p == 0 for p in band)

print('[1] Lichtman (4.1)-(4.8), exact finite CRT law, NOT an asymptotic test')
L = D(256)
X = int(L.exp())
alpha, beta, zeta = F(1,32), F(15,32), F(13,25)
B = int((beta-alpha)*8)
assert B == 3
bounds = [(L**(D(1)/32)*2**i).exp() for i in range(B+1)]
assert bounds[-1]<N and all(abs(b-b.to_integral_value())>D('1e-12') for b in bounds)
bands = [[p for p in primes if a<p<=b] for a,b in zip(bounds,bounds[1:])]
print('L=256 X=floor(exp L) endpoints floors',*[int(x) for x in bounds])
joint = {(0,0):F(1)}
for j,band in enumerate(bands):
    v=sum(F(1,p) for p in band)
    u=prod(F(p-1,p) for p in band)
    w=prod(F(p-2,p) for p in band)
    states={(0,0):w,(1,0):u-w,(0,1):u-w,(1,1):1-2*u+w}
    assert min(states.values())>=0 and sum(states.values())==1
    new=defaultdict(F)
    for (s,t),mass in joint.items():
        for (a,b),m in states.items():
            new[s+a,t+b]+=m*mass
    joint=new
    print('band',j+1,len(band),'V=%.9f miss=%.9f both_miss=%.9f'%(float(v),float(u),float(w)))
assert sum(joint.values())==1
print('k=1 E=%.9f EE=%.9f'%(float(sum(v for (i,j),v in joint.items() if i<3)),
                              float(sum(v for (i,j),v in joint.items() if max(i,j)<3))))
for b in [6,12,32,128]:
    k=2
    count=sum(comb(b,i) for i in range(3*k))
    assert count+sum(comb(j-1,3*k-1)*2**(b-j) for j in range(3*k,b+1))==2**b
    print('ideal independent half-hit B=%d E=%s EE=%s'%(b,F(count,2**b),F(count**2,4**b)))
for bits in product((0,1),repeat=12):
    hit=[i for i,v in enumerate(bits) if v]
    if len(hit)<6: continue
    active=hit[:6:3]
    assert 2**(active[1]-active[0])>=8>19/3
    assert sum(all(bits[i] for i in J) and sum(bits[:J[-1]+1])==6 for J in combinations(hit,6))==1

print('[2] exact Ramare weights, determinant, phase transport')
small=[[5,7],[13,17]]
for n in range(1,12001):
    choices=[[p for p in band if n%p==0] for band in small]
    mass=sum(F(1,prod(1+omega(n//(p*q),band) for band in small)) for p,q in product(*choices))
    assert mass<=1
    if all(n%(p*p) for band in small for p in band):
        assert mass==int(all(choices))
# A genuine supported determinant in one box for (6.1), k=1. No large-k estimate assumed.
m,r=[p for p in range(10**10+1,10**10+250,2) if prime(p)][:2]
a,b=5,7
assert bands[0]==[a,b] and 4<=a<b<=16
h=3
M=m-1
Z=(L**(D(13)/25)).exp()
assert Z<m<r<=2*M
lower=X//a+1
q0=(h*pow(a,-1,m)*r*pow(r,-1,m)+h*pow(b,-1,r)*m*pow(m,-1,r))%(m*r)
q=lower+(q0-lower)%(m*r)
n,s=(a*q-h)//m,(b*q-h)//r
NN=X//M*9//10
assert M**100>X and NN**100>X and X<=4*M*NN<=12*X
assert NN<n<=2*NN and NN<s<=2*NN and m*n+h==a*q and r*s+h==b*q
assert b*m*n-a*r*s==h*(a-b) and gcd(b*m,s)==gcd(a*r,n)==1
print('M',M,'m,r',m,r,'N digits',len(str(NN)),'q digits',len(str(q)),'det',h*(a-b))
for h in [1,-3,11,30]:
    # Small box: compare the complex second moment with the coprime determinant + exact diagonal.
    vals={5:1,7:1j,11:-1,13:-1j}
    rows=[(p,m,n,vals[p]*1j**((m+2*n)%4)) for p in vals for m in range(17,30) for n in range(31,50)]
    groups=defaultdict(list)
    for p,m,n,c in rows:
        if (m*n+h)%p==0: groups[(m*n+h)//p].append((p,m,n,c))
    moment=sum(int((sum(u[3] for u in row)*sum(u[3] for u in row).conjugate()).real) for row in groups.values())
    diag=sum(c*d.conjugate() for row in groups.values() for p,m,n,c in row for b,r,s,d in row if p==b)
    off=sum(c*d.conjugate() for p,m,n,c in rows for b,r,s,d in rows if p!=b and b*m*n-p*r*s==h*(p-b))
    assert moment==diag+off
    for u,v in [(7,3),(11,5),(17,13)]:
        c=(-pow(v,-1,u))%u
        d=(1+c*v)//u
        def transform(i,j): return (u*i-h*c*j,v*i-h*d*j)
        for i,j in product(range(1,15),range(1,10)):
            x,y=transform(i,j)
            assert u*y-v*x==-h*j
            assert (gcd(x,y)==1)==(gcd(i,j)==gcd(i,h)==1)
    print('h',h,'moment',moment,'shared',int(diag.real),'coprime',int(off.real))
# Independent finite phase laws, including a zero mean and an imaginary mean.
for values in ([1,-1,1,-1],[1,-1,1,1]):
    terms=[(x*d)*(y*d).conjugate() for x,y,d in product(values,[1j,-1j,1j,1j],[1j,-1j])]
    assert sum(terms)/len(terms)==sum(values)/4*(-0.5j)
for p in (5,7,11):
    for h in (1,-3):
        lines=Counter()
        for u,c in product(range(p),repeat=2):
            if u or c:
                key=(-h*c*pow(u,-1,p))%p if u else p
                lines[key]+=p
        assert len(lines)==p+1 and set(lines.values())=={p*(p-1)}
print('Hughes Lemma 31 primitive vectors and projective masses OK')

print('[3] symbolic exponent budgets, not numerical evidence of cancellation')
for eps in (F(1,4),F(1,10),F(1,100)):
    a,b,j,r=eps/8,F(1,2)-eps/8,eps/32,F(1,2)
    assert r-b-j==1-b-j-r==3*eps/32>0
    # Hughes c=2^t, kappa=eps/32; choose some explicit moment precision
    t=int(12/eps)
    g=(b-j)*F(t,t+3)
    assert g>F(1,2)-eps/2 and 2*b+3*j<1
    E=40
    K=int((2*E+2)/j)+1
    assert (b+2*j-K*j)/2 < -E
    print('eps',eps,'Lichtman gamma,2gamma,slack',b-a,2*(b-a),r-b-j,
          'Hughes t,gamma,2gamma,path exponent,K',t,g,2*g,2*b+3*j,K)
# Exact large scales L=2^(320d), eps=1/10; no floating point powers.
for d in (1,10,100):
    J=2**d
    R=2**(160*d-1)
    B=152*d
    assert 2**B==2**(156*d)//2**(4*d)
    assert J*2**(156*d)*2**(3*d)==2*R
    print('log2 L',320*d,'B',B,'log2 J,2R',d,160*d,'log2(J L^beta/(2R))',-3*d)
print('alpha  1-cos(2pi alpha)  cap=min(1,d)  mixed/double method limits=1/2,1')
for x in [0,1/64,1/16,1/8,1/6,1/4,1/3,0.49,0.5]:
    d=1-cos(2*pi*x)
    print('%.8f %.9f %.9f'%(x,d,min(1,d)))
for U in [16,64,256,1024]:
    a=0.2/sqrt(U)
    print('U',U,'alpha',a,'principal cost main %.8f model modulus %.8f'%((1-cos(2*pi*a))*U,exp((cos(2*pi*a)-1)*U)))
for mstar in [F(0),F(1,100),F(1,25),F(1,2),F(1)]:
    print('M*/U',mstar,'normalized Stage2 exponent / beta = min(1/A,',mstar/40,')')
print('[4] amplitude, shift and AP adversaries')
big=[1]*(N+1)
li=[1]*(N+1)
mu=[1]*(N+1)
for n in range(2,N+1):
    p=spf[n]
    big[n]=max(p,big[n//p])
    li[n]=-li[n//p]
    mu[n]=0 if n//p%p==0 else -mu[n//p]
for z in (7,31,97,397):
    rough=sum(spf[n]>z for n in range(2,N+1))+1
    smooth=sum(p<=z for p in big[1:])
    D0=fsum(1/p for p in primes if p<=z)
    print('z',z,'rough',rough,'smooth',smooth,'rough M* %.8f'%D0)
    assert rough>=1+sum(p>z for p in primes)
band=bands[1]
ok=[n for n in range(1,10001) if not omega(n,band)]
assert 0<len(ok)<10000 and sum(omega(n,band) for n in ok)==0
print('single zero band',min(band),max(band),'survivors',len(ok),'marked survivors 0')
def legendre(n,p):
    x=pow(n,(p-1)//2,p)
    return -1 if x==p-1 else x
for p in [5,11,17,47,101]:
    def chi(n): return legendre(n,p)*legendre(n,3)
    assert sum(legendre(n,p)*legendre(n+1,p) for n in range(p))==-1
    assert sum(chi(n)*chi(n+p) for n in range(3*p))==1-p
    assert sum(legendre(n,p)*legendre(n+p,p) for n in range(p))==p-1
    assert all(legendre(n,p)==1 for n in range(1,10000,p))
    print('r',p,'h=1',F(-1,p),'h=r twisted',F(1-p,3*p),'AP b=1 mod r: 1')
for y in (5,11,13):
    P=[p for p in primes if p<=y]
    h=prod(P)
    assert all(omega(n,P)==omega(n+h,P) for n in range(1,5001))
    print('primorial',h,'correlation 1')
def isolated(start,H,h,l,b,base,cut):
    assert start+H+h<=N and cut**2>start+H+h
    ns=list(range(start+1+(b-start-1)%l,start+H+1,l))
    assert cut*l>=H
    choices={}
    for n in ns:
        p=big[n+h]
        if p>cut and l%p and base[n]:
            assert p not in choices
            choices[p]=base[n]*li[(n+h)//p]
    def corr(sign):
        def f(v):
            acc=1
            while v>1:
                p=spf[v]
                acc*=sign*choices[p] if p in choices else -1
                v//=p
            return acc
        return sum(base[n]*f(n+h) for n in ns)
    u,v=corr(1),corr(-1)
    assert u-v==2*len(choices)>0
    print('lambda' if base is li else 'mu','start,H,h,l,b',start,H,h,l,b,
          'isolated',len(choices),'of',len(ns),'sums',u,v)
for f in [li,mu]:
    isolated(200000,3000,7,1,0,f,3000)
    isolated(0,200000,1,97,2,f,2062)
    isolated(0,5000,350000,1,0,f,5000)
    isolated(100000,100000,1,1,0,f,100001)
    for z in [2,3,5,7,11]:
        val=sum(f[n]*legendre(n+z,z) for n in range(1,N+1))
        assert val==sum(f[n]*legendre(n,z) for n in range(1,N+1))
print('[5] matched M* and amplitude, exactly rational')
X=12000
P=[p for p in primes if p<=X//2]
for z in [3,7,19]:
    goal=sum(F(1,p) for p in P if p<=z)
    gap=goal
    weights={}
    for p in reversed(P):
        w=min(1,p*gap)
        weights[p]=w
        gap-=F(w,p)
    assert gap==0 and sum(F(w,p) for p,w in weights.items())==goal
    v=[F(1)]*(X+1)
    for n in range(2,X+1):
        v[n]=v[n//spf[n]]*weights.get(spf[n],0)
    smooth=sum(big[n]<=z for n in range(1,X+1))
    assert sum(v[1:])>smooth
    print('z',z,'common amplitude',goal,'M*=harmonic primes minus amplitude',
          'smooth sum',smooth,'upper-prime sum %.6f'%float(sum(v[1:])))

print('[6] non-unit AP and weighted even-order sieve')
# Units modulo 8 are generated by -1,5. All four characters are real.
units = {(-1)**i * 5**j % 8: (i, j) for i, j in product(range(2), repeat=2)}

def char8(a, i, j):
    s, t = units[a % 8]
    return (-1)**(i*s + j*t)

for a, t, b in product((5*13, 5*17, 7*13, 7*17), range(16), range(8)):
    lifted = sum(char8(a, i, j)*char8(u, i, j) for u in units if u*t % 8 == b
                 for i, j in product(range(2), repeat=2))
    assert lifted == 4*int(a*t % 8 == b)

def elementary(weights):
    """Coefficients of product (1 + weight*T), in increasing degree."""
    coeffs = [F(1)]
    for weight in weights:
        coeffs = [a + b*weight for a, b in zip(coeffs + [0], [0] + coeffs)]
    return coeffs

def alternating(coeffs, order):
    return sum((-1)**j * a for j, a in enumerate(coeffs[:order+1]))

sieve = {5: (F(1), F(2, 3)), 7: (F(1, 4), F(1)), 11: (F(3, 5), F(0)), 13: (F(1), F(1))}
density = [(a+b)/p for p, (a,b) in sieve.items()]
model = elementary(density)
full = prod(1-d for d in density)
assert alternating(model, 4) == full
assert 0 <= alternating(model, 2)-full <= model[3]
period = prod(sieve)
for h in (-3, 1, 3):
    total = [F(0)]*5
    for t in range(period):
        n = 8*t+4
        weights = [a*(n%p == 0)+b*((n+h)%p == 0) for p,(a,b) in sieve.items()]
        coeffs = elementary(weights)
        assert alternating(coeffs, 3) <= prod(1-w for w in weights) <= alternating(coeffs, 2)
        total = [u+v for u,v in zip(total, coeffs)]
    assert total == [period*v for v in model]
    print('h', h, 'AP 4 mod 8 period', period, 'product', full, 'order 2', alternating(model, 2))

print('[7] rough convolution identity and shared-prime obstruction')
def divisors(n):
    return [d for d in range(1, n+1) if n%d == 0]

def convolution(f, g, n):
    return sum(f[d]*g[n//d] for d in divisors(n))

size = 1024
rough = [int(i == 1 or spf[i] > 3) for i in range(size+1)]
mob = [v*mu[i] for i,v in enumerate(rough)]
trunc = [v*(i <= 13) for i,v in enumerate(mob)]
tail = [a-b for a,b in zip(mob, trunc)]
part = [convolution(trunc, rough, i) for i in range(size+1)]
rem = [int(i == 1)-v for i,v in enumerate(part)]
for i in range(1, size+1):
    assert convolution(mob, rough, i) == int(i == 1)
    assert mob[i] == 2*trunc[i]-convolution(trunc, part, i)+convolution(tail, rem, i)
# 5*6 - 5*6 = 1*(5-5), but neither quotient (6+1)/5 is integral.
assert 5*6-5*6 == 1*(5-5) and (6+1)%5 != 0
print('rough identity through', size, 'shared-prime false positive excluded')
print('PASS')
