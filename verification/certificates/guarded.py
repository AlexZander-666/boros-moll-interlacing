import sys
if not __debug__ or sys.flags.optimize:
    raise RuntimeError("verification requires ordinary Python with assertions enabled")
"""Construct polynomial certificates. Floats only select candidates. Exact checks decide."""
from fractions import Fraction as F
from math import isqrt
from enclosure import sin2,D as H
from pilot import data,best,dot
cases=[('A',0,F(1,2),F(53,100)),('A',F(1,2),1,F(53,100)),
       ('A',1,F(3,2),F(30,100)),('A',F(3,2),2,F(40,100)),
       ('A',2,3,F(56,100)),('A',3,4,F(69,100)),('A',4,5,F(76,100)),('A',5,0,F(79,100)),
       ('B',F(173,100),3,F(45,100)),('B',3,4,F(66,100)),('B',4,5,F(76,100)),('B',5,0,F(79,100))]
D=10**9
P=10**12

def ceil(n,d):return -(-n//d)
def root(n,d=1):return isqrt(n//d)+1

def candidate(g,d,Q):
    # Scalar field input integers represent 1/D. Add rational slack to every coefficient.
    q=[F(x,D)+F(1,10**9) for x in Q]+[F(int(g>0),10**9)]
    gg,dd=F(g,D),F(d,D)
    S=[F(0)]*6
    if g:
        M,L=data(float(gg),float(dd))
        l=[F(1),-dd/(2*gg)]
        for j in range(1,5):l.append((j*l[-2]-dd*l[-1])/(2*gg))
        h=dot(l,q)
        j=int(h>0)
        _,sq=best(M,L,-1 if j else 1,2)
        u,v=round(sq[j+1]*D/2),round(sq[-1]**.5*D)
        assert u<0 and v>0
        S=[F(w,D*D) for w in ([0]*j+[D*D,2*u*D,u*u+2*v*D,2*u*v,v*v]+[0]*(1-j))]
        rho=-h/dot(l,S)
        assert rho>=0
        z=[a+rho*b for a,b in zip(q,S)]
        a=[F(0)]*7
        for i in range(5,0,-1):a[i-1]=(z[i]-dd*a[i]+(i+1)*a[i+1])/(2*gg)
        assert z[0]==dd*a[0]-a[1]
    else:
        j,u,v,rho=0,0,0,F(0)
        a=[F(0)]*7
        for i in range(4,-1,-1):a[i]=(q[i]+(i+1)*a[i+1])/dd
    return tuple(round(x*P) for x in a[:5])+(j,-u,v,round(rho*P))

def check(g,d,Q,c):
    a,b,e,f,h,j,u,v,r=c
    assert h>0 and min(Q)>=0 and a>=0
    assert g>=0 and (g>0 or d>0) and j in (0,1) and min(r,u,v)>=0
    g2=2*g
    R=[d*a-D*b,d*b+g2*a-2*D*e,d*e+g2*b-3*D*f,d*f+g2*e-4*D*h,d*h+g2*f,g2*h]
    S=[0]*j+[r*D*D,-2*r*D*u,r*(u*u+2*D*v),-2*r*u*v,r*v*v]+[0]*(1-j)
    for i,(rr,ss,qq) in enumerate(zip(R,S,Q+[0])):
        assert (rr-qq*P)*D>=ss,(i,g,d,Q,c,(rr-qq*P)*D-ss)

def box(A,l,h,L,K):
    a0,a,b0,b=(D,D,l,h) if A else (l,h,D,D)
    if A:
        if K and (1955*b0)**2*513>(1000*D)**2*K**4: return
        y=root(b*b,2052)
    else:
        if K and 2052*a0>D*(1+K*K)**2:return
        y=min(D//4,root(D**3,2052*a0)) if a0 else D//4
    t=root(D*a,513)
    limit=ceil(2012*a*b,1000*D)
    if L:t=min(t,ceil(limit*D**2,L*L))
    if L>=D:
        pp=min(limit,ceil(K*K*t,1)) if K else limit
        ss=root(pp*t)
        mm=t
    else:
        ss=t;pp=ceil(K*t,1)
        mm=ceil(t*D,L) if L else 51*D//100
    return a0,a,b0,b,t,ss,pp,mm,y

def target(box,lo,hi):
    a0,a,b0,b,t,s,p,m,y=map(lambda x:F(x,D),box)
    z,w=F(lo,D),F(hi,D)
    A=(1+w)/2
    c=a*A
    g=F(98,100)*a0*(1+z)/2
    if g>b*t:g-=b*t;d=b0
    else:d=F(68,100)*b0
    d-=3*t
    if g<F(7,100):g=0
    Q1=(F(7,2)+3*y)*s+F(1007,1000)*m*b
    Q2=2*s*A*t+F(1007,1000)*m*c+F(208,100)*w*(2*s*t+p/2)+s*2*((1-F(405,1000)*(1-2*y))*b+5*t/4)
    Q3=F(208,100)*w*t*(s*t+p/2+F(1007,1000)*b*(m*t+s/2))
    Q4=F(208,100)*w*t*(A*t*(s*t+p/2)+F(1007,1000)*c*(m*t+s/2))+s*c*t/3
    return int(g*D),d*D//1,[0]+[ceil((q*D).numerator,(q*D).denominator) for q in [Q1,Q2,Q3,Q4]]

def records(N=40,M=100):
    angles=[sin2(i,N) for i in range(N+1)]
    for case in cases:
        branch,L,K,goal=case
        for i in range(M):
            boxdata=box(branch=='A',i*D//M,(i+1)*D//M,round(L*D),F(str(K)))
            if not boxdata:continue
            cells=[]
            for lo,hi in zip(angles,angles[1:]):
                z,w=lo.lo*D//H,ceil(hi.hi*D,H)
                g,d,Q=target(boxdata,z,w)
                c=candidate(g,d,Q)
                check(g,d,Q,c)
                cells.append((z,w,g,d,Q,c))
            yield case,i,boxdata,cells

if __name__=='__main__':
    worst={};counts={};nc=0;neg=[0]*5
    for c,i,boxdata,cells in records():
        val=sum(cell[-1][0] for cell in cells)
        assert val*1000 < (round(c[-1]*1000)-1)*P*len(cells),(c,i,val/(P*len(cells)))
        worst[c]=max(worst.get(c,0),val)
        counts[c]=counts.get(c,0)+1
        nc+=len(cells)
        for j in range(5):neg[j]+=sum(cell[-1][j]<0 for cell in cells)
    if nc != 15520 or len(worst)!=12: raise RuntimeError("incomplete certificate")
    for c in cases: print(c,counts[c],ceil(worst[c],40),'units 10^-12')
    print('cells',nc,'negative P coefficients',neg)
