"""Independent check of all scalar facts emitted to Lean, including links."""
from fractions import Fraction
from itertools import combinations, permutations
from json import loads
from pathlib import Path
from r78_seed_verify_triangle import candidates

DATA=Path(__file__).with_name("r78_sound_scalar.json")

def main():
    table={(m,d):(roots,ns) for m,d,roots,ns in loads(DATA.read_text())}
    for m in (7,8):
        total=[0,0,0,0]
        for d in candidates(m):
            roots,ns=table.pop((m,d))
            # Distinct row positions at m<=8; cap collision fibres at two.
            def w(a,b):return min(2,sum((i*a-j*b)%d==0 for i,j in permutations(range(1,m+1),2))) if a!=b else 0
            from functools import lru_cache
            w=lru_cache(None)(w)
            rat={a*pow(b,-1,d)%d:Fraction(a,b) for a,b in permutations(range(1,m+1),2)}
            raw={(1,x,y) for x,y in combinations(sorted(rat),2)
                 if (r:=y*pow(x,-1,d)%d) in rat and rat[x]*rat[r]!=rat[y]}
            seed={min(tuple(sorted(z*pow(p,-1,d)%d for z in a)) for p in a) for a in raw}
            assert sorted(tuple(ns[i][0]) for i in roots)==sorted(seed)
            T=m*(m-1)
            for i,(a,ys,ps,kids) in enumerate(ns):
                assert len(a)==len(set(a)) and len(ys)==len(ps) and len(set(ys))==len(ys)
                A=set(a); q=m-len(A); assert q>=0
                def p(y):return sum(w(x,y) for x in a)
                b=sum(w(x,y) for x,y in combinations(a,2))+q*(q-1)+(7 if m==7 else 10)
                assert b<T
                if q:
                    # Lean only needs coverage for residues in an actual high completion:
                    # all such residues are units. Nonunits cannot have positive cross.
                    assert {y for y in range(d) if y not in A and p(y)>0}==set(ys)
                else:
                    assert not ys
                selected={y for y,j in kids}
                assert len(selected)==len(kids)
                if q:
                    for i_y,(y,c) in enumerate(zip(ys,ps)):
                        assert b+p(y)+(q-1)*c+sum(max(p(z)-c,0) for z in ys[i_y+1:])<T or y in selected
                for y,j in kids:
                    assert 0<=j<i and set(ns[j][0])==A|{y}
                total[2]+=len(kids)
                total[3]+=bool(kids)
            total[0]+=len(roots)
            total[1]+=len(ns)
        print(m,"roots/nodes/edges/branch_states",*total)
    assert not table

if __name__=="__main__":main()
