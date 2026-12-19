import sys
if not __debug__ or sys.flags.optimize:
    raise RuntimeError("verification requires ordinary Python with assertions enabled")
"""Independent exact recomposition of the differential inequality."""
from guarded import records,D,P,check
from fractions import Fraction as F

def test(g,d,Q,C):
    a=list(C[:5]);j,u,v,r=C[5:]
    assert j in (0,1) and r>=0
    assert g>=0 and (g>0 or d>0)
    left=[0]*6
    for i,x in enumerate(a):
        left[i]+=x*d*D
        left[i+1]+=2*g*x*D
        if i:left[i-1]-=i*x*D**2
    for i,x in enumerate([D,-u,v]):
        for h,y in enumerate([D,-u,v]):
            left[i+j+h]-=x*y*r
    for i,q in enumerate(Q):
        left[i]-=q*P*D
    return all(x>=0 for x in left)
if __name__=='__main__':
    total=0
    for case,i,box,cells in records():
        for z,w,g,d,Q,C in cells:
            assert test(g,d,Q,C)
            total+=1
            if total in [1,241,5300,15520]:
                corrupt=C[:4]+(C[4]-10**9,)+C[5:]
                assert not test(g,d,Q,corrupt)
                try:check(g,d,Q,corrupt)
                except AssertionError:print('bad quartic rejected by both',total)
                else:raise RuntimeError('missed corruption')
    assert total==15520
    print('all algebraic cells recomposed',total)
