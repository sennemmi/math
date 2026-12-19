"""Proof kernel: no linear algebra libraries, HNF, search, finite-group bound or Lean.
Only checks equality of integer vectors, full permutations, all i<j choices, and a finite acyclic tree."""
import json,sys
from pathlib import Path
path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('n4_integer_proof.json')
P=json.loads(path.read_text(encoding='utf8')); n=P['n'];assert type(n) is int and n==4
D=2*(n-1); rec=P['nodes'];assert rec and sys.flags.optimize==0
def unit(i,s):
    assert 0<=i<n and s in (0,1)
    return [int(i!=0 and q==s*(n-1)+i-1) for q in range(D)]
def sub(u,v):return [x-y for x,y in zip(u,v)]
def collapse(i,j,side):return sub(unit(i,side),unit(j,side))
def col(i,j,perm,s):
    X=collapse(i,j,0);Y=collapse(perm[i],perm[j],1)
    return [a+2*b if s==0 else 2*a+b for a,b in zip(X,Y)]
def witness(src,out,co):
    assert len(co)==len(src) and all(type(z)==int for z in co)
    assert len(out)==D
    assert all(sum(k*v[j] for k,v in zip(co,src))==out[j] for j in range(D))
for r in rec:
    assert all(len(v)==D and all(type(z)==int for z in v) for v in r['L'])
def witness_list(source,target,rows):
    assert len(target)==len(rows)
    for v,c in zip(target,rows):witness(source,v,c)
# If both orientations fail, the identity fails in direction A+2B. By simultaneous
# renumbering its colliding two positions become 0 and 1; translations set a0=b0=0.
witness_list([col(0,1,range(n),0)],rec[0]['L'],P['rootw'])
state=[0]*len(rec); from collections import Counter
stats=Counter()
def verify(k):
    assert type(k)==int and 0<=k<len(rec) and state[k]!=1
    if state[k]==2:return
    state[k]=1; v=rec[k];L=v['L']
    if 'dup' in v:
        s,i,j=v['dup'];assert s in (0,1) and 0<=i<j<n;witness(L,collapse(i,j,s),v['w']);stats['leaves']+=1
    else:
        s=v['orient'];p=v['perm'];assert s in (0,1) and sorted(p)==list(range(n)); E=v['edges']
        assert len(E)==n*(n-1)//2
        idx=0
        for i in range(n):
            for j in range(i+1,n):
                c,weights=E[idx];idx+=1; assert type(c)==int and 0<=c<len(rec)
                witness_list(L+[col(i,j,p,s)],rec[c]['L'],weights);verify(c)
                stats['edges']+=1
        stats['internal']+=1
    state[k]=2
verify(0);assert all(s==2 for s in state)
assert len(rec)==773 and stats==dict(leaves=475,internal=298,edges=1788)
print('PASS: universal n='+str(n)+' over ALL additive abelian groups; nodes='+str(len(rec))+' '+str(dict(stats)))
