import sys
if not __debug__ or sys.flags.optimize:
    raise RuntimeError("verification requires ordinary Python with assertions enabled")
"""Fixed-point rational intervals. No third-party or floating-point arithmetic."""
from fractions import Fraction as F
from math import isqrt

D = 10**40
class I:
    __slots__ = ('lo','hi')
    def __init__(self,x,y=None):
        if y is not None:
            assert isinstance(x,int) and isinstance(y,int) and x<=y
            self.lo,self.hi=x,y
        else:
            f=F(x)*D
            self.lo=f.numerator//f.denominator
            self.hi=-((-f.numerator)//f.denominator)
    def __repr__(self):
        return '[%d,%d]e-7'%(self.lo//(D//10**7),-((-self.hi)//(D//10**7)))
    def __add__(self,b):
        if isinstance(b,int):return I(self.lo+D*b,self.hi+D*b)
        return I(self.lo+b.lo,self.hi+b.hi)
    __radd__=__add__
    def __neg__(self):return I(-self.hi,-self.lo)
    def __sub__(self,b):return self+(-b)
    def __rsub__(self,b):return -self+b
    def __mul__(self,b):
        if isinstance(b,int):
            if b<0:return I(self.hi*b,self.lo*b)
            return I(self.lo*b,self.hi*b)
        if self.lo>=0 and b.lo>=0:
            return I(self.lo*b.lo//D,-(-self.hi*b.hi//D))
        t=(self.lo*b.lo,self.lo*b.hi,self.hi*b.lo,self.hi*b.hi)
        return I(min(t)//D,-(-max(t)//D))
    __rmul__=__mul__
    def __truediv__(self,b):
        if isinstance(b,int):
            assert b>0
            return I(self.lo//b,-(-self.hi//b))
        return self*b.inv()
    def __rtruediv__(self,b):return self.inv()*b
    def inv(self):
        assert self.lo>0
        return I(D*D//self.hi,-(-D*D//self.lo))
    def sqrt(self):
        assert self.lo>=0
        return I(isqrt(D*self.lo),isqrt(D*self.hi)+1)
    def smaller(self,b):return I(min(self.lo,b.lo),min(self.hi,b.hi))
    def larger(self,b):return I(max(self.lo,b.lo),max(self.hi,b.hi))
    def radius(self):return max(abs(self.lo),abs(self.hi))
    def widen(self,r):return I(self.lo-r,self.hi+r)
def atan_inv(n):
    # Alternating partial sums. Machin follows by taking tangents.
    s=sum((F((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(44)), F(0))
    return I(I(s).lo,I(s+F(1,89*n**89)).hi)
pi=16*atan_inv(5)-4*atan_inv(239)
def sin2(i,N):
    if i==0:return I(0)
    if i==N:return I(1)
    x=pi*i/N
    q=-x*x
    c=t=I(1)
    for j in range(1,30):
        t=t*q/((2*j-1)*(2*j))
        c=c+t
    # The cosine series is alternating with decreasing terms here after j=1.
    return (1-c.widen(t.radius()))/2
