"""Rigorous lower bound in the circular chord Poisson limit.
The regular n-gon limit itself is NOT proved by this computation.
Python 3.10+, standard library, no floating-point arithmetic in tests.
"""
import math
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError("Keep assertions enabled.")

def arctan_inv(m,last):
    return sum(F((-1)**j, (2*j+1)*m**(2*j+1)) for j in range(last+1))
lo=F(3141592653589793238,10**18)
hi=lo+F(1,10**18)
assert lo < 16*arctan_inv(5,15)-4*arctan_inv(239,4)
assert hi > 16*arctan_inv(5,16)-4*arctan_inv(239,5)
log2lo=sum(F(2,(2*j+1)*3**(2*j+1)) for j in range(17))
zeta3hi=sum(F(1,j**3) for j in range(1,1001))+F(1,2000000)
tanner=lo**2*log2lo-F(1,3)-F(7,36)*hi**2-F(7,2)*zeta3hi
assert tanner>F(381466,10**6)

N,M,S=16000,100,10**12

def cos_trunc(x,last):
    return sum((-x*x)**i/math.factorial(2*i) for i in range(last+1))

def bounds(j):
    if j==0:return 0,0
    if j==M:return S,S
    a=(1-cos_trunc(lo*j/M,20))/2
    b=(1-cos_trunc(hi*j/M,21))/2
    A,B=math.floor(S*a),math.ceil(S*b)
    assert 0<=A<=B<=S
    return A,B

xs=[bounds(j) for j in range(M+1)]
score=0
for i in range(N//5,N):
    i2,i4=i*i,i**4
    A=0
    for j,(l,u) in enumerate(xs):
        d=S-u+i2*u//(N*N)
        m=math.isqrt(S*(l+i4*(S-l)//(N**4)))
        assert d*m>0
        A+=(1 if j==0 or j==M else 2)*((S**3+d*m-1)//(d*m))
    # A/(2*M*S) upper bounds the angular mean everywhere on this interval.
    B=i+1
    score+=S*3*(B**7-i**7)*8**4*N**9*(2*M*S)**2//(7*(N+B)**8*(N*N+B*B)**4*A*A)
ratio=12*tanner*F(score,S)/hi**2
assert ratio>F(37518,10**5)
print("Certified lower bounds rounded down to 12 places")
for k,v in [("Tanner",tanner),("I",F(score,S)),("face fraction",ratio),("coefficient",ratio/24)]:
    print(k,math.floor(S*v),"/",S)

