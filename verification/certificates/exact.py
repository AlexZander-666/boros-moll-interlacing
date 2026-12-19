"""Verify frozen witnesses by integer and rational arithmetic."""
import sys
if not __debug__ or sys.flags.optimize:
    raise RuntimeError("verification requires ordinary Python with assertions enabled")
from guarded import cases,F,D,P,H,ceil,sin2,box,target,check
from adversarial import test
from pathlib import Path
def verify(path):
    angles=[sin2(j,40) for j in range(41)]
    count=0
    with open(path,'r',encoding='ascii') as f:
        for branch,L,K,bound in cases:
            peak=0;live=0
            for i in range(100):
                x=box(branch=='A',D*i//100,D*(i+1)//100,int(L*D),F(K))
                if x is None:continue
                total=0
                live+=1
                for j,(lo,hi) in enumerate(zip(angles,angles[1:])):
                    z,w=lo.lo*D//H,ceil(hi.hi*D,H)
                    g,d,Q=target(x,z,w)
                    row=list(map(int,f.readline().split()))
                    if len(row)!=9:raise RuntimeError(('missing or malformed cell',count))
                    check(g,d,Q,row)
                    if not test(g,d,Q,row):raise RuntimeError(('dual inequality rejected',count))
                    total+=row[0]
                    count+=1
                if F(total,40*P)+F(1,1000)>=bound:raise RuntimeError(('failed average',branch,L,K,i))
                peak=max(peak,total)
            if not live:raise RuntimeError(('empty range',branch,L,K))
            print(branch,L,K,live,ceil(peak,40),'units 10^-12')
        if count!=15520 or f.read().strip():raise RuntimeError('unexpected certificate length')
    print('verified integer cells',count)
if __name__=='__main__':
    verify(Path(__file__).resolve().parent/'witness.txt')
