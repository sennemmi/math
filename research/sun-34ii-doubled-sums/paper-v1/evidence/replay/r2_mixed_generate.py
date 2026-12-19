"""Construct mixed periodic half-filled fibers, independently of the matching solver."""
import itertools, random, collections
from pathlib import Path
P=Path(__file__).resolve().parent; rng=random.Random(34122026)
def make_group(ds):
    import math
    N=math.prod(ds); coords=[]; mult=[]; q=1
    for d in ds:mult.append(q);q*=d
    for x in range(N):coords.append(tuple(x//k%d for k,d in zip(mult,ds)))
    def enc(x):return sum(u*v for u,v in zip(mult,x))
    zero=(0,)*len(ds)
    H=[x for x in coords if all(not (v%2) for v in x)]
    reps=[x for x in coords if all(v<=1 for v in x)]
    parity=[v for v in range(1,1<<len(ds)) if all(not(v>>j&1) or d%4==0 for j,d in enumerate(ds))]
    def cut(c):
        v=rng.choice(parity); t=rng.randrange(2)
        return {x for x in H if sum((y//2)*(v>>j&1) for j,y in enumerate(x))%2==t}
    h=len(H)
    def shape(k):
        S=cut(None)
        if k==h:return set(H)
        if k==h-1:return set(H)-{rng.choice(H)}
        if rng.random()<0.29:
            two=[x for x in H if x!=zero and all(2*y%d==0 for y,d in zip(x,ds))]
            if two:
                g=rng.choice(two); pairs={tuple(sorted((x,tuple((a+b)%d for a,b,d in zip(x,g,ds))))) for x in H}
                S=set().union(*(set(l) for l in rng.sample(sorted(pairs),max(1,min(len(pairs),k//2)))))
        if len(S)>k:S-=set(rng.sample(sorted(S),len(S)-k))
        if len(S)<k:S.update(rng.sample(sorted(set(H)-S),k-len(S)))
        return S
    sizes=sorted(set([h//2,max(2,h//2-1),h//2+1,h-1,h]))
    def draw_sizes(k,total):
        # Must contain a half block plus at least one non-half block.
        half=h//2; ans=[half]; rem=total-half
        possible={(0,0)}
        for i in range(1,k):possible.update({(i,v+s) for j,v in list(possible) if j==i-1 for s in sizes})
        for j in range(k-2,-1,-1):
            opts=[s for s in sizes if (j,rem-s) in possible]
            if not opts:return None
            s=rng.choice(opts);ans.append(s);rem-=s
        rng.shuffle(ans);return ans if max(ans)!=min(ans) else None
    def make_side(sizes):
        points=[]
        for c,k in zip(rng.sample(reps,len(sizes)),sizes):
            for x in shape(k):points.append(enc(tuple((a+b)%d for a,b,d in zip(c,x,ds))))
        return sorted(points)
    def doubset(A):return {enc(tuple(2*u%d for u,d in zip(coords[a],ds))) for a in A}
    def gen(A,B):
        gens=set()
        for S in (A,B):
            x0=coords[S[0]];gens.update(tuple(2*(x-y)%d for x,y,d in zip(coords[s],x0,ds)) for s in S)
        T={zero};todo=[zero]
        while todo:
            t=todo.pop()
            for g in gens:
                u=tuple((x+y)%d for x,y,d in zip(t,g,ds))
                if u not in T:T.add(u);todo.append(u)
        return len(T)
    cases=[]
    seen=set()
    while len(cases)<220:
        k=rng.randint(2,min(9,len(reps)));ka=rng.randint(max(2,k-1),min(len(reps),k+1))
        lo=max((k-1)*min(sizes)+h//2,(ka-1)*min(sizes)+h//2);hi=min((ka-1)*h+h//2,(k-1)*h+h//2)
        if lo>hi:continue
        n=rng.randint(lo,hi);sa=draw_sizes(k,n);sb=draw_sizes(ka,n)
        if not sa or not sb:continue
        A=make_side(sa);B=make_side(sb)
        if len(doubset(A))==n or len(doubset(B))==n or gen(A,B)!=h:continue
        if (tuple(A),tuple(B)) in seen:continue
        seen.add((tuple(A),tuple(B)));cases.append((A,B))
    return cases
def txt(A):return ','.join(map(str,A))
with (P/'r2_mixed_input.tsv').open('w',newline='') as f:
    for ds in [(12,2,2),(12,2,2,2),(16,2,2),(16,2,2,2),(4,4,4),(8,8),(16,4),(24,2,2)]:
        pairs=make_group(ds)
        for A,B in pairs:f.write('case '+'x'.join(map(str,ds))+' '+str(len(A))+' A='+txt(A)+' B='+txt(B)+'\n')
        print(ds, len(pairs), min(len(a) for a,b in pairs),max(len(a) for a,b in pairs),flush=True)
