"""Exact local shift multiset support by DP with explicit unused output, encoding count bins in base 16. h<=8."""
import itertools,collections,json
from pathlib import Path
def plus(x,y,D):
 z=0;k=1
 for q in D:z+=k*((x//k%q+y//k%q)%q);k*=q
 return z
def survey(D):
 h=1
 for q in D:h*=q
 H=list(range(h));op=[[plus(x,y,D) for y in H] for x in H];neg=[next(y for y in H if op[x][y]==0) for x in H]
 code=lambda m:sum(1<<(4*x) for x in m)
 hist={k:{code(m):m for m in itertools.combinations_with_replacement(H,k)} for k in range(1,h+1)}
 rows=[]; tally=collections.Counter()
 for mask in range(1,1<<h):
  S=tuple(x for x in H if mask>>x&1);k=len(S)
  trans={sum(1<<op[x][d] for x in S) for d in H}
  if mask!=min(trans):continue
  stab=[d for d in H if all(op[x][d] in S for x in S)];rset={code(tuple(op[t][neg[x]] for x,t in zip(S,T))) for T in itertools.permutations(H,k)}
  missing=sorted(set(hist[k])-rset); mset=[hist[k][z] for z in missing]; all_even=sum(all(m.count(y)%2==0 for y in set(m)) for m in mset)
  sample=lambda cond: next((list(m) for m in mset if cond(m)),None)
  rows.append(dict(S=S,k=k,stab=stab,count=len(missing),even_bad=all_even,first=sample(lambda m:True),even_example=sample(lambda m:all(m.count(y)%2==0 for y in set(m)))))
  tally[(k,len(stab),bool(missing))]+=1
 print(D, 'aperiodic with failures:', [(r['S'],r['count'],r['first']) for r in rows if len(r['stab'])==1 and r['count']],'; even hist failures (partial S):',[(r['S'],r['even_example']) for r in rows if r['k']<h and r['even_bad']],'; number row orbits',len(rows),flush=True)
 return rows
out={str(k):survey(k) for k in [(6,),(8,),(4,2),(2,2,2)]};Path('r2_local.json').write_text(json.dumps(out,indent=1));