#!/usr/bin/env python3
"""Exact finite tests; none is used in the large-group proof."""
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from itertools import combinations, product
from math import prod


def add_table(moduli):
    A = list(product(*(range(m) for m in moduli)))
    to_i = {x:i for i,x in enumerate(A)}
    return [[to_i[tuple((a+b)%m for a,b,m in zip(x,y,moduli))]
             for y in A] for x in A]


def mask(I):
    return sum(1 << x for x in I)


def members(v):
    while v:
        p = v & -v
        yield p.bit_length()-1
        v ^= p


def witnesses(T,t):
    n = len(T)
    universe = (1 << n)-1
    holes = list(combinations(range(n),t))
    reps = sorted({min(tuple(sorted(T[h][a] for h in H)) for a in range(n)) for H in holes})
    inverse = tuple(row.index(0) for row in T)

    def group_sum(items):
        s=0
        for x in items:
            s=T[s][x]
        return s

    hole_sums = {group_sum(H) for H in holes}
    all_sum = group_sum(range(n))

    @lru_cache(None)
    def search(R,C,U):
        if not R:
            return ()
        best = None
        i_best = None
        for i in members(R):
            z = [(j,T[i][j]) for j in members(C) if not (U >> T[i][j]) & 1]
            if not z:
                return None
            if best is None or len(z)<len(best):
                best,i_best=z,i
                if len(z)==1:
                    break
        for j,s in best:
            v=search(R^(1<<i_best),C^(1<<j),U|(1<<s))
            if v is not None:
                return ((i_best,j),)+v
        return None

    d=Counter()
    for A,B in product(reps,repeat=2):
        R,C=universe^mask(A),universe^mask(B)
        query=T[inverse[all_sum]][T[group_sum(A)][group_sum(B)]]
        possible=query in hole_sums
        w=search(R,C,0)
        if w is None:
            d["no matching despite sum" if possible else "sum obstruction"]+=1
        else:
            assert possible
            assert sorted(x for x,_ in w)==list(members(R))
            assert sorted(y for _,y in w)==list(members(C))
            assert len({T[x][y] for x,y in w})==len(w)
            assert group_sum(sorted(set(range(n))-{T[x][y] for x,y in w}))==query
            d["matching"]+=1
        search.cache_clear()
    return len(reps),d


def partitions(m):
    if m==0:
        yield ()
    else:
        for P in partitions(m-1):
            yield P+((m-1,),)
            for j,B in enumerate(P):
                yield P[:j]+(B+(m-1,),)+P[j+1:]


@lru_cache(None)
def determinant(T):
    if not T:
        return 1
    return sum((-1)**i*T[0][i]*determinant(tuple(row[:i]+row[i+1:] for row in T[1:]))
               for i in range(len(T)) if T[0][i])


def unit_minors(r):
    P=tuple(partitions(r))
    N=U=0
    for A,B in product(P,repeat=2):
        rows=[tuple(i in a for i in range(r)) for a in A]
        rows += [tuple(-int(i in b) for i in range(r)) for b in B]
        for k in range(1,r+1):
            for R,C in product(combinations(rows,k),combinations(range(r),k)):
                T=tuple(tuple(row[i] for i in C) for row in R)
                d=determinant(T)
                assert abs(d)<=1
                U+=abs(d)
                N+=1
    return N,U


def exact_threshold_arithmetic():
    L=86000
    S=Fraction
    gamma,delta=S(1,380),S(1,950)
    assert gamma/2-delta==S(1,3800)
    assert S(1,180)-delta/15-2*gamma-S(1,40000)>S(1,6000)
    assert S(1,32)-S(37,48)/30==S(1,180)
    assert L//3800 > 29*S(7,10) and 4800*L < 2**29
    assert L*S(1,950)>126*S(7,10) and L<2**17
    assert L*S(1,40000)>3*S(7,10)


def both_antipodal_formula(limit=500):
    for h in range(3,limit+1):
        full = set(range(2*h)) - {0,h}
        R,C,Z = set(),set(),set()
        for u,b in product(range(1,h),(False,True)):
            v = (u+1 if u+1<h else 1) if b else u
            rb = (h%2 == 0 and u > h//2) ^ b
            cb = ((v > h//2) if h%2 == 0 else (v == h//2+1)) ^ b
            r,c = u+h*rb,v+h*cb
            z = (r+c)%(2*h)
            if not b:
                w = 1 if h%2 != 0 and u == h//2+1 else 2*u
            elif u+1<h:
                w = ((1 if h%2 == 0 else 0) if u == h//2 else 2*u+1)
            else:
                w = 0 if h%2 == 0 else h
            assert z == w
            R.add(r)
            C.add(c)
            Z.add(z)
        assert R == C == full and len(Z) == len(full)


if __name__=="__main__":
    exact_threshold_arithmetic()
    groups=[(8,), (4,2), (2,2,2), (3,3), (6,2), (4,3)]
    for G in groups:
        T=add_table(G)
        for t in range(1,min(5,len(T))):
            r,c=witnesses(T,t)
            print(f"{G!s:10} t={t}: {r*r} normalized boards; {dict(sorted(c.items()))}")
            if G==(2,2,2) and t==2:
                assert c["sum obstruction"]==7 and not c["no matching despite sum"]
    N,U=unit_minors(4)
    print(f"{N} two-partition square minors checked; {U} unit determinants")
    both_antipodal_formula()
    print("Both-antipodal formula checked: h=3..500")
