"""MO 514678. Exact identities for the long signed square-discriminant packing.
Six-term progression from Ho2ru #1462276.
Ten-term progression from brennanmceachran #2401998, #2402000.
https://lefttosolve.com/api/desk/board?problem=mo-514678
Uses integer arithmetic and polynomial interpolation only.
"""
from math import gcd, isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

S = (108,144,144,108,162,108,144,144,108,162)
B = (146,200,184,142,201,166,136,392,230,393)
U = (324,288,288,324,270,324,288,288,324,270)
V = (454,384,384,410,367,370,528,528,818,623)

def low(j):
    return (2-3*j,-6*j,-3*j-2,3*j-2,6*j,3*j+2)

def high(j,i):
    k,i = divmod(i,10)
    return S[i]*(j+k)+B[i]

def D(a,b,c):
    return b*b-4*a*c

def rescheck():
    assert all((B[i]-B[h])%gcd(S[i],S[h]) for i in range(10) for h in range(i))
    assert all(s%6==0 and b%6 for s,b in zip(S,B))
    assert min(high(7,i)-108*7 for i in range(10))>140 and min(S)==108
    assert max(S)==162 and max(B)==393
    # Quadratics in j. Three distinct samples prove each identity.
    for j in range(3):
        f=low(j)+low(j+1)
        for i,r in enumerate((4,9*j-2,9*j+2,4,9*j+2,9*j+7)):
            assert D(*f[i:i+3])==r*r
        for i in range(10):
            assert high(j,i)**2+4*high(j,i-1)*high(j,i+1)==(U[i]*j+V[i])**2
        A,C=high(j,0),high(j,1)
        assert D(-3,A,C)==(108*j+154)**2
        r=j
        assert 9+8*high(216*r*r+85*r+7,0)==(432*r+85)**2
    assert low(1)[3:][::-1] == (5,6,1)
    assert D(6,1,-2)==49 and D(1,-2,-3)==16

def build(m,J,L):
    assert m>=1 and L>=1 and J>=7
    assert 3*m+2 < 108*J+142 and 162*(J+L-1)+393 <= 6*m
    old=[a for j in range(1,m+1) for a in low(j)][3:][::-1]
    H=[(-1)**(i//2)*high(J,i) for i in range(10*L)]
    return old+[-2,-3]+H+[0]+[-v for v in reversed(H)]

def verify(r):
    J=216*r*r+85*r+7
    m=36*J+46
    L=J//3
    N=6*m
    P=build(m,J,L)
    assert len(set(P))==len(P)==N+20*L
    assert min(P)>=-N and max(P)<=N
    assert all((d:=D(*P[i:i+3]))>=0 and isqrt(d)**2==d for i in range(len(P)-2))
    assert 162*len(P)>=167*N-3540 and 162*len(P)<=167*N
    print(r,N,len(P),len(P)/(2*N+1))

rescheck()
for r in [0,1,2,3]:
    verify(r)
print("PASS all symbolic checks and four complete examples")

