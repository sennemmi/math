"""Independent checker: no search, just compare exact histograms of shifts and direct outputs."""
from itertools import product
from collections import Counter
from pathlib import Path
import json,hashlib
root=Path(__file__).parent;blob=(root/'r2_cube_cert.json').read_bytes();P=json.loads(blob)
assert __debug__
def shift(m,t):return sum(1<<(x^t) for x in range(8) if (m>>x)&1)
all_s={min(shift(m,t) for t in range(8)) for m in range(1,256)};assert set(map(int,P))==all_s
def target(k,rem,par):
 if k==8:
  if rem==0 and par<=1:yield ()
  return
 for v in range(rem+1):
  if par+(v&1)<=1:
   for w in target(k+1,rem-v,par+(v&1)):yield (v,)+w
N=0
for m in all_s:
 S=[v for v in range(8) if (m>>v)&1];out=set()
 for t in P[str(m)]:
  assert all('0'<=c<='7' for c in t) and len(t)==len(S); D=[int(c) for c in t];assert len({a^b for a,b in zip(S,D)})==len(S)
  mu=tuple(D.count(y) for y in range(8));assert mu not in out;out.add(mu)
 assert out==set(target(0,len(S),0))
 N+=len(out)
print('PASS:',len(all_s),'row orbits and',N,'prescribed histograms; SHA-256',hashlib.sha256(blob).hexdigest())