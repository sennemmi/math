"""Exact, universal search over abelian groups for n=4. No finite-group cutoff.
Rows are a canonical integral Hermite basis, NOT the rational span.
Each live permutation must have a collision in any counterexample.
Output a replayable branching certificate, checked separately.
"""
from itertools import permutations,combinations
from collections import Counter
from functools import lru_cache
import argparse,json,time,sys
from pathlib import Path
base=Path(__file__).resolve().parent
P=argparse.ArgumentParser();P.add_argument("--n",type=int,default=4);P.add_argument("--seconds",type=int,default=480);P.add_argument("--prefix",default="symbolic");args=P.parse_args()
n=args.n;d=2*(n-1); ed=list(combinations(range(n),2));t0=time.monotonic(); stats=Counter();trace=[];seen={};hard={};aborted=False
def diff(j,k,side):
    a=[0]*d
    if j:a[side*(n-1)+j-1]+=1
    if k:a[side*(n-1)+k-1]-=1
    return tuple(a)
bad=[diff(i,j,s) for s in (0,1) for i,j in ed]
rows=[];masks=[]
def fix(v):
    return tuple(-x for x in v) if next(x for x in v if x)<0 else tuple(v)
def index(v):
    v=fix(v)
    if v not in rows: rows.append(v)
    return rows.index(v)
for s in (0,1):
 for perm in permutations(range(n)):
    g=[]
    for i,j in ed:
        a=diff(i,j,0);b=diff(perm[i],perm[j],1)
        g.append(index([ (1+s)*x+(2-s)*y for x,y in zip(a,b)]))
    masks.append(tuple(g))
def add(M,v):
    # canonical row HNF using only unimodular operations
    l=[list(r) for r in M]+[list(v)]; k=0
    for j in range(d):
        q=next((t for t in range(k,len(l)) if l[t][j]),None)
        if q is None:continue
        l[k],l[q]=l[q],l[k]
        for t in range(k+1,len(l)):
            while l[t][j]:
                u=l[k][j]//l[t][j]
                l[k]=[x-u*y for x,y in zip(l[k],l[t])]
                l[t],l[k]=l[k],l[t]
        if l[k][j]<0:l[k]=[-x for x in l[k]]
        for t in range(k):
            u=l[t][j]//l[k][j]
            if u:l[t]=[x-u*y for x,y in zip(l[t],l[k])]
        k+=1
        if k==len(l):break
    return tuple(tuple(r) for r in l[:k])
def normal(M,v):
    v=list(v)
    for row in M:
        j=next(i for i,x in enumerate(row) if x)
        u=v[j]//row[j]
        if u:v=[x-u*y for x,y in zip(v,row)]
    return tuple(v)
def undirected(v,M):
    v=normal(M,v)
    return min(v,normal(M,tuple(-x for x in v)))
def solve(M):
    if M in seen:return seen[M]
    if time.monotonic()-t0>args.seconds:raise TimeoutError
    k=len(trace);seen[M]=k;trace.append(None);stats['states']+=1
    # store full rows for independent validation (not used by checker for branch arithmetic)
    for i,b in enumerate(bad):
        if not any(normal(M,b)):
            trace[k]=[M,"duplicate",i]; stats['pruned']+=1;return k
    rownorm=[normal(M,v) for v in rows];uncovered=[(j,arr) for j,arr in enumerate(masks) if not any(not any(rownorm[i]) for i in arr)]
    if not uncovered:
        raise RuntimeError("UNIVERSAL COUNTEREXAMPLE "+repr(M))
    # Lower branching by normal residue classes; lookahead for dead child lattice.
    candidates=[]
    for j,arr in uncovered:
        classes={}
        for i in arr:
            r=rownorm[i]; neg=normal(M,tuple(-x for x in r));key=min(r,neg)
            if key not in classes:classes[key]=i
        candidates.append((len(classes),j,list(classes.values())))
    candidates.sort()
    best=None;branches=None
    for _,j,inds in candidates[:min(3,len(candidates))]:
        nxt=[add(M,rows[i]) for i in inds]
        cnt=sum(1 for x in nxt if x not in seen and all(any(normal(x,b)) for b in bad))
        score=(cnt,len(nxt))
        if best is None or score<best:best=score;branches=(j,inds,nxt)
        if cnt==0:break
    j,inds,nxt=branches
    result=[solve(x) for x in nxt];
    # record child for all six collision placements (sign-quotient duplicates agree)
    ch={x:v for x,v in zip(nxt,result)}
    trace[k]=[M,"perm",j,[ch[add(M,rows[i])] for i in masks[j]]];stats['internal']+=1;return k
# Independent labels translate a0,b0 to zero. For a hypothetical failure the identity
# permutation has a collision, and simultaneous relabeling of the pair moves it to (0,1).
first=masks[0][0]
try:
    root=solve(add((),rows[first]));assert None not in trace
    (base/f"{args.prefix}_certificate.json").write_text(json.dumps({"n":n,"initial":first,"nodes":trace},separators=(",",":")),encoding="utf-8")
    status="complete"
except TimeoutError: status="timed out (not a proof)"
except RuntimeError as e: status=str(e)
res=dict(n=n,status=status,stats=stats,elapsed=time.monotonic()-t0)
(base/f"{args.prefix}_status.json").write_text(json.dumps(res),encoding="utf-8")
print(res,flush=True)
