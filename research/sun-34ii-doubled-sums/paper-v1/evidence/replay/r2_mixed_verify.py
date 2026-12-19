"""Verify positive witnesses using coordinate arithmetic independent of the C++ search."""
import collections, hashlib, itertools, json
from pathlib import Path
P=Path(__file__).resolve().parent
def ls(s):return list(map(int,s.split(',')))
def dec(x,ds):
    out=[]
    for d in ds:x,r=divmod(x,d);out.append(r)
    assert x==0
    return tuple(out)
def calc(x,y,ds,t):
    return tuple(((1+t)*u+(2-t)*v)%d for u,v,d in zip(x,y,ds))
I=(P/'r2_mixed_input.tsv').read_text().splitlines()
R=(P/'r2_mixed_witnesses.tsv').read_text().splitlines()
assert len(I)==len(R)
stats={}; status=collections.Counter()
for line,res in zip(I,R):
    _,grp,num,ra,rb=line.split();gr,aa,bb,tt,pr=res.split('\t')
    assert grp==gr and 'A='+aa==ra and 'B='+bb==rb
    ds=list(map(int,gr.split('x'))); A=[dec(a,ds) for a in ls(aa)];B=[dec(b,ds) for b in ls(bb)];n=int(num)
    assert n==len(set(A))==len(set(B))
    for S in [A,B]:
        assert len({tuple(2*x%d for x,d in zip(s,ds)) for s in S})<n
        fiber=collections.Counter(tuple(x%2 for x in v) for v in S)
        h=1
        for d in ds:h*=d//2
        assert h//2 in fiber.values() and len(set(fiber.values()))>1
    if tt=='?':status['unknown']+=1
    else:
        t=int(tt);assert t in [0,1];perm=ls(pr);assert sorted(perm)==list(range(n))
        assert len({calc(A[i],B[perm[i]],ds,t) for i in range(n)})==n;status[('reverse' if t else 'forward')]+=1
    if gr not in stats:stats[gr]=[0,0,10**9,0]
    v=stats[gr];v[0]+=1;v[1]+=(tt!='?');v[2]=min(n,v[2]);v[3]=max(n,v[3])
out={'counts':dict(status),'by_group_cases_witnessed_minN_maxN':stats,'certificate_sha256':hashlib.sha256((P/'r2_mixed_witnesses.tsv').read_bytes()).hexdigest()}
print(json.dumps(out,indent=2))
