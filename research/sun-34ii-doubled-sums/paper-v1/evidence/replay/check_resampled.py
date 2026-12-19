import csv,collections,itertools
from pathlib import Path
files=list(Path('.').glob('unresolved_*.txt')); key=collections.Counter()
for f in files:
 for s in f.read_text().splitlines():
  tag,g,n,a,b=s.split();key[g,a[2:],b[2:]]+=1
tot=collections.Counter()
for g,a,b,direc,perm in csv.reader(open('witnesses_resampled.tsv'),delimiter='\t'):
 assert key[g,a,b]>0
 key[g,a,b]-=1
 if direc=='?': tot['unknown']+=1;continue
 A=list(map(int,a.split(',')));B=list(map(int,b.split(',')));v=list(map(int,perm.split(',')));ds=list(map(int,g.split('x')));s=int(direc);assert s in (0,1) and sorted(v)==list(range(len(A)))
 def coords(x):
  r=[]
  for m in ds:r.append(x%m);x//=m
  assert x==0
  return r
 R={tuple(((1+s)*x+(2-s)*y)%m for x,y,m in zip(coords(A[i]),coords(B[j]),ds)) for i,j in enumerate(v)}
 assert len(R)==len(A);tot['witnesses']+=1
assert sum(key.values())==0
print(dict(tot))