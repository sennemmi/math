from r2_mixed_verify import P,ls,dec
from collections import Counter, defaultdict
from itertools import product
by=defaultdict(Counter)
for line in (P/'r2_mixed_input.tsv').read_text().splitlines():
    _,gr,n,ra,rb=line.split();ds=ls(gr.replace('x',','));H=list(product(*[range(0,d,2) for d in ds]));flags=[]
    for data in (ra,rb):
        blocks=defaultdict(set)
        for x in [dec(v,ds) for v in ls(data[2:])]:blocks[tuple(c%2 for c in x)].add(x)
        def periodic(S):
            return any(all(tuple((a+b)%d for a,b,d in zip(x,t,ds)) in S for x in S) for t in H if any(t))
        flags.append(any(2*len(S)==len(H) and periodic(S) for S in blocks.values()))
    by[gr][sum(flags)]+=1
print('periodic half blocks on 0/1/2 sides:')
for gr,v in by.items():print(gr,[v[i] for i in range(3)])
print('total',[sum(v[i] for v in by.values()) for i in range(3)])
