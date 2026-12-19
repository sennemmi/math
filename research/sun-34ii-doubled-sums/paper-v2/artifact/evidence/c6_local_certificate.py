"""Exact local lemmas for every proper shape in C6; and independent tests of the reductions."""
from itertools import combinations,combinations_with_replacement,permutations,product
from collections import Counter
from math import factorial
def hist(v):return tuple(sorted(v))
def rep(v):return min(hist((x+d)%6 for x in v) for d in range(6))
I=(0,3);J=(0,2,4);K=(0,1,2,4);L=(0,1,3,4)
def predicted(s,u):
 d=Counter(u); ks=set(d); par={v%2 for v in ks}; tr={v%3 for v in ks}
 if s==I:return not(len(ks)==2 and len(tr)==1)
 if s==J:return not(len(par)==1 and len(ks)==2)
 if s==K:return not(len(par)==1 and sorted(d.values())==[2,2])
 if s==L:return not(len(tr)==1 and sorted(d.values())==[1,3])
 return True
def direct(s):
 return {hist((o-x)%6 for o,x in zip(ys,s)) for ys in permutations(range(6),len(s))}
def verify():
 total=0;orbits=0
 for k in range(1,6):
  for s in sorted({rep(v) for v in combinations(range(6),k)}):
   orbits+=1
   possible=direct(s);fails=0
   for u in combinations_with_replacement(range(6),k):
    # Independently try all permutations of the proposed shifts (opposite enumeration to direct()).
    ok=any(len({(x+y)%6 for x,y in zip(s,p)})==k for p in set(permutations(u)))
    assert ok==(u in possible)==predicted(s,u)
    fails+=not ok;total+=1
   print(s,len(possible),fails)
 for s,parts in [(L,[I,I]),(K,[J,(0,)])]:
  cur={()}
  for t in parts:cur={hist(x+y) for x in cur for y in direct(t)}
  assert cur==direct(s)
 assert (orbits,total)==(12,923)
 # Additional local allocation checks.
 p=direct(I);t=direct(J)
 assert len({hist(x+y) for x in p for y in t})==252 # multisets of 5 from 6 options = C(10,5)
 assert all(any(hist(w) in t for w in combinations(u,3)) for u in combinations_with_replacement(range(6),5))
 assert all(any(hist(w) in p for w in combinations(u,2)) for u in combinations_with_replacement(range(6),3))
 print('local proper orbits',orbits,'histogram/orbit pairs',total,'virtual split identities, mixed buffer, local selection passed')
if __name__=='__main__':
 if not __debug__:raise SystemExit('Assertions required')
 verify()
