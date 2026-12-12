"""Exact checks for A358746, A358782, A358783. Python 3, no dependencies.
Run with assertions enabled. Optional arguments select individual n.
The filter is finite-field arithmetic. It cannot certify a positive match:
every such match is proved over Q(zeta_n), including the equality of roots.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import isqrt
from functools import lru_cache
import sys
if not __debug__:
    raise RuntimeError("Assertions required.")

# Polynomials represented in Z[x]/(x^N-1), enough for all evaluations below.
class R(dict):
    def __add__(s,t):
        r=R(s)
        for i,c in t.items():
            r[i]=r.get(i,0)+c
            if not r[i]: del r[i]
        return r
    def __neg__(s):
        return R((i,-c) for i,c in s.items())
    def __sub__(s,t): return s+-t
    def __mul__(s,t):
        if type(t) is int: return R((i,c*t) for i,c in s.items() if c*t)
        r=R()
        for i,a in s.items():
            for j,b in t.items():
                k=(i+j)%N
                r[k]=r.get(k,0)+a*b
        return R((i,c) for i,c in r.items() if c)
    def bar(s): return R(((-i)%N,c) for i,c in s.items())
    def zero(s):
        v=dict(s)
        for t in range(N-1,len(PHI)-2,-1):
            if t in v and v[t]:
                b=v[t]
                for j,c in enumerate(reversed(PHI)):
                    v[t-j]=v.get(t-j,0)-b*c
        return not any(v.values())
    def red(s): return sum(c*POW[i] for i,c in s.items())%P
    def real_sign(s):
        assert s==s.bar()
        v=sum(c*COS[i] for i,c in s.items())
        if abs(v)>2*sum(map(abs,s.values())): return 1 if v>0 else -1
        assert s.zero(), "increase cosine precision"
        return 0

@lru_cache(None)
def cyclo(n):
    f=[-1]+[0]*(n-1)+[1]
    for i in range(1,n):
        if n%i: continue
        g=cyclo(i)
        q=[0]*(len(f)+1-len(g))
        for k in reversed(range(len(q))):
            a=q[k]=f[k+len(g)-1]
            for j,b in enumerate(g): f[k+j]-=a*b
        assert not any(f)
        f=q
    return f

# Machin's identity with alternating arctangent bounds, then Taylor to degree 56.
def atan1(m):
    return sum(F((-1)**j,(2*j+1)*m**(2*j+1)) for j in range(28))
PI=16*atan1(5)-4*atan1(239)
assert 16*F(1,57*5**57)+4*F(1,57*239**57) < F(1,10**32)
def cosines(n):
    from math import factorial
    assert F(4**58,factorial(58)) < F(1,10**32)
    den=10**34
    pi=round(den*PI)
    ret=[]
    for i in range(n//2+1):
        x=F(2*i*pi,n*den)
        term=total=F(1)
        for j in range(1,29):
            term*=-x*x/((2*j-1)*(2*j))
            total+=term
        ret.append(round(total*10**24))
    return [ret[min(i,n-i)] for i in range(n)]

def field(n):
    # A single primitive residue and an odd prime, certified by trial division.
    p=10**10//n*n+1
    while p%2==0 or any(p%i==0 for i in range(3,isqrt(p)+1,2)): p+=n
    y=2
    while pow(y,(p-1)//2,p)!=p-1: y+=1
    for b in range(2,1000):
        x=pow(b,(p-1)//n,p)
        v=[pow(x,k,p) for k in range(n)]
        if len(set(v))==n and pow(x,n,p)==1: return p,v,y
    raise ArithmeticError

def sqrt_p(x):
    if not x:return 0
    if pow(x,(P-1)//2,P)!=1:return None
    t=P-1
    m=0
    while t%2==0: t//=2;m+=1
    c=pow(NR,t,P)
    v=pow(x,t,P)
    r=pow(x,(t+1)//2,P)
    while v!=1:
        i=1;w=v*v%P
        while w!=1: w=w*w%P;i+=1
        assert i<m
        b=pow(c,1<<(m-i-1),P)
        r=r*b%P;c=b*b%P;v=v*c%P;m=i
    assert r*r%P==x
    return r

def x(i):return R({i%N:1})
def anchor(U,others):
    u=U.bar()
    R0=x(0)*4-U*u
    hits=0
    groups=defaultdict(list)
    polys=set()
    for V in others:
        if V==U:continue
        v=V.bar()
        a=u-v
        b=V*v*2-U*v-u*V
        c=(U-V)*R0
        sg=(b*b-a*c*4).real_sign()
        if sg>0:continue
        hits+=1-sg
        A,B,C=a.red(),b.red(),c.red()
        assert A and C
        inv=pow(A,-1,P)
        B,C=B*inv%P,C*inv%P
        assert (B,C) not in polys, "choose another prime"
        polys.add((B,C))
        d=(B*B-4*C)%P
        assert (d==0)==(sg==0), "choose another prime"
        r=sqrt_p(d)
        if r is not None:
            for t in {(-B+r)*((P+1)//2)%P,(-B-r)*((P+1)//2)%P}:
                groups[t].append((a,b,c))
    multi=Counter()
    for G in groups.values():
        if len(G)<2:continue
        (a,b,c),(d,e,f)=G[:2]
        H=a*e-b*d
        J=a*f-c*d
        assert H.red()!=0 and (J*J-H*(b*f-c*e)).zero(), "spurious modular match"
        for d,e,f in G[2:]:
            assert ((a*e-b*d)*J-(a*f-c*d)*H).zero(), "distinct lifted roots"
        multi[len(G)+1]+=1
    return hits,multi

def exact(n):
    global N,P,POW,NR,PHI,COS
    assert n>=3
    N=n
    PHI=cyclo(n)
    COS=cosines(n)
    P,POW,NR=field(n)
    M=(n-1)//2
    circles=[x(i)+x(i+j) for j in range(1,M+1) for i in range(n)]
    if n%2==0: circles.append(R())
    H=0; multi=Counter()
    for i in range(1,M+1):
        h,t=anchor(x(0)+x(i),circles)
        H+=n*h
        for k,r in t.items():multi[k]+=r*n
    if n%2==0:
        H+=2*n*M
        if n>=4:multi[n-1]+=n
    assert H%2==0
    I=H//2
    V,E=I,H
    counts={}
    for k,g in sorted(multi.items()):
        assert g%k==0
        counts[k]=g//k
        V-=(k*(k-1)//2-1)*(g//k)
        E-=k*(k-2)*(g//k)
    if n>3:
        assert counts[n-1]>=n
        counts[n-1]-=n
    if n%4==0:
        assert counts[n]>=1
        counts[n]-=1
    counts={k:r for k,r in counts.items() if r}
    if n%2:
        assert not counts
        assert V==I-n*((n-1)*(n-2)//2-1)
        assert E==2*V+n*(n-3)
    return V,E-V+1,E,I,counts

if __name__=='__main__':
    from hashlib import sha256
    data=[]
    for n in (list(map(int,sys.argv[1:])) or range(2,43)):
        if n==2: # one circle with two marked vertices, handled separately
            print(2,2,1,2,"two marked points")
            data.append("2 2 1 2\n")
            continue
        V,Faces,E,I,t=exact(n)
        print(n,V,Faces,E,I,t,flush=True)
        data.append(f"{n} {V} {Faces} {E}\n")
    print("n V bounded_faces E (LF) SHA256:",sha256(''.join(data).encode()).hexdigest())

