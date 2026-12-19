import sys
if not __debug__ or sys.flags.optimize:
    raise RuntimeError("verification requires ordinary Python with assertions enabled")
"""Engineering estimates only. All floating-point outputs are untrusted."""
import math
from functools import lru_cache
from math import sin, pi,sqrt,exp,erfc
@lru_cache(None)
def data(g,d):
    if g<0.07:
        assert d>0
        M=[1/d]
        for j in range(1,6):M.append(M[-1]*j/d)
        return M,None
    H=d/(2*sqrt(g))
    M=[sqrt(pi)/(2*sqrt(g))*exp(H**2)*erfc(H)]
    M.append((1-d*M[0])/(2*g))
    L=[1,-d/(2*g)]
    for j in range(1,5):
        for A in M,L:A.append((j*A[j-1]-d*A[j])/(2*g))
    return M,L
def dot(a,b):return sum(i*j for i,j in zip(a,b))
def square(u,v):return [1,2*u,u*u+2*v,2*u*v,v*v]
def best(M,L,sigma,m):
    # generalized Rayleigh quotient min M(p^2) / sigma L(p^2)
    j = 0 if sigma>0 else 1
    den=M[j+2]*M[j+4]-M[j+3]**2
    V=(M[j+1]*M[j+3]-M[j+2]**2)/den
    U=(M[j+2]*M[j+3]-M[j+1]*M[j+4])/den
    candidates=[]
    if m==1: r=[(-M[j+1]/M[j+2],0)]
    else:r=[(U,V),(.85*U,.75*V),(1.1*U,1.15*V),(.95*U,.95*V)]
    for u,v in r:
        poly=[0]*j+square(u,v)
        D=sigma*dot(poly,L)
        if D>0:candidates.append((dot(poly,M)/D,poly))
    assert candidates,(sigma,M,L)
    return min(candidates)
