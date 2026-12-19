"""Local elementary 2-cubical paired-shift certificates. Outputs one actual assignment for every
translation orbit of S and every multiset with at most one odd multiplicity; no symmetries required in checker."""
import itertools,json,collections
from pathlib import Path
H=range(8);P={}
for mask in range(1,256):
 S=tuple(x for x in H if mask>>x&1)
 if mask!=min(sum(1<<(x^t) for x in S) for t in H):continue
 k=len(S); target={tuple(sorted(ys+ys+z)) for ys in itertools.combinations_with_replacement(H,k//2) for z in (((w,) for w in H) if k%2 else [()])}
 found={}
 for T in itertools.permutations(H,k):
  D=''.join(str(x^y) for x,y in zip(S,T)); sd=tuple(sorted(map(int,D)))
  if sd in target and sd not in found:found[sd]=D
  if len(found)==len(target):break
 assert set(found)==target,(S,next(iter(target-found.keys())))
 P[str(mask)]=list(sorted(found.values()))
Path('r2_cube_cert.json').write_text(json.dumps(P,separators=(',',':')))
print('orbits',len(P),'witnesses',sum(map(len,P.values())))