#!/usr/bin/env python3
"""Explicit 3-hole formula checks. No search of all C_1024 boards."""
from collections import Counter, defaultdict
from itertools import permutations, product
from math import gcd
from random import Random

from c2m_three_checks import pair_mates, paired_antipodes, verify


def near(u, r):
    H = r // 2
    return u if u < H else (u+1 if u < r-1 else H)


def sharp(u, r):
    H = r // 2
    return u//2 if not u % 2 else (r-1 if u == 1 else H + u//2 - 1)


def incidence(h, E, holes):
    """Signed 2-cover; per coordinate give {actual allowed} or None on singleton."""
    E = [tuple(x%h for x in edge) for edge in E]
    N = len(E)
    rhs = [sum(edge)//h % 2 for edge in E]
    assert all(sum(edge) % h == 0 for edge in E)
    buckets = defaultdict(list)
    for i,edge in enumerate(E):
        for j,x in enumerate(edge): buckets[j,x].append(i)
    if any(len(v)>2 for v in buckets.values()): return None
    adj = [[] for _ in range(N+len(buckets))]
    for (j,x), inds in buckets.items():
        v = len(rhs)
        H = holes[j]
        if H is None:
            rhs.append(1 if len(inds)==2 else None)
        else:
            z = tuple(int(x+k*h not in H) for k in (0,1))
            assert sum(z)==len(inds)
            rhs.append(1 if len(inds)==2 else z[1])
        for i in inds:
            edge=3*i+j
            adj[i].append((v,edge)); adj[v].append((i,edge))
    for j,H in enumerate(holes):
        if H is not None:
            assert all(len(buckets.get((j,x),())) == (int(x not in H)+int(x+h not in H)) for x in range(h))
    bits=[0]*(3*N)
    unseen=set(range(len(rhs)))
    while unseen:
        q=[unseen.pop()]
        for v in q:
            for w,_ in adj[v]:
                if w in unseen: unseen.remove(w); q.append(w)
        root=next((v for v in q if rhs[v] is None),q[0])
        if rhs[root] is not None and sum(rhs[v] for v in q)%2: return None
        seq=[root]; prev={root:-1}
        for v in seq:
            for w,e in adj[v]:
                if w not in prev: prev[w]=e; seq.append(w)
        for v in reversed(seq[1:]):
            if rhs[v] is not None:
                bits[prev[v]]=(rhs[v]+sum(bits[e] for w,e in adj[v] if e!=prev[v]))%2
    T=[tuple(x+h*bits[3*i+j] for j,x in enumerate(e)) for i,e in enumerate(E)]
    assert all(sum(e)%(2*h)==0 for e in T)
    assert all(len({e[j] for e in T})==N for j in range(3))
    for j,H in enumerate(holes):
        if H is not None:
            assert {e[j] for e in T}==set(range(2*h))-set(H)
    return T


def two_sheets(h,F,G,delete):
    edges={(i,x) : (x,f[x],(-x-f[x])%h) for i,f in enumerate((F,G)) for x in range(h)}
    assert len(set(delete))==len(delete) in (2,3)
    for pos in delete: edges.pop(pos)
    return list(edges.values())


def p_holes(n,R,C,E,P):
    verify(n,R,C,E)
    h=n//2
    missing=set(range(n))-{(u+v)%n for u,v in E}
    assert Counter(z%h for z in missing)==Counter((u+v)%h for u,v in P.items())
    return E,P


def relative(n,R,C):
    """Solutions keyed by E-P pairing, so an outer scale can request 3 distinct rungs."""
    h=n//2
    re=sorted(R,key=lambda x:(x%2,x)); co=sorted(C,key=lambda x:(x%2,x))
    if sum(x%2 for x in re)>1:
        for E,P in relative(n,{(x+1)%n for x in R},C):
            yield p_holes(n,R,C,[((x-1)%n,y) for x,y in E],{(x-1)%n:y for x,y in P.items()})
        return
    if sum(y%2 for y in co)>1:
        for E,P in relative(n,R,{(y+1)%n for y in C}):
            yield p_holes(n,R,C,[(x,(y-1)%n) for x,y in E],{x:(y-1)%n for x,y in P.items()})
        return
    if not re[2]%2 and co[2]%2:
        yield from one_mixed(n,re,co)
        return
    if re[2]%2 and not co[2]%2:
        for E,P in one_mixed(n,co,re):
            yield p_holes(n,R,C,[(y,x) for x,y in E],{y:x for x,y in P.items()})
        return
    assert re[2]%2 and co[2]%2
    yield from both_mixed(n,re,co)


def both_mixed(n,R,C):
    h=n//2; r=h//2; H=r//2
    for l,j in product(range(2),repeat=2):
        a0,b0=R[l],C[j]
        rr=[(v-a0)%n for v in (a0,R[1-l],R[2])]
        cc=[(v-b0)%n for v in (b0,C[1-j],C[2])]
        a,ao,b,bo=[w%h for w in (*rr[1:],*cc[1:])]
        p,q,v,t=a//2,bo//2,ao//2,b//2
        F=list(range(h))
        if (p+q-v-t)%2:
            G=[(2*(u+q-p)+1)%h if e==0 else (2*(u+t-v))%h for u in range(r) for e in (0,1)]
            candidates=[G]
        else:
            delta,eps=q-v,t-p
            candidates=[]
            if H>=2:
                dd=((delta-eps+H)//2)%H
                if H<=4:
                    branches=[(0,0,(-dd)%H)]
                else:
                    branches=[(0,0 if dd==0 else dd,0)]
                    D=dd if dd<=H-2 else dd-H
                    branches.append((1,H+max(D,0),H+max(-D,0)))
                for branch,U,V in branches:
                    lo,hi=(0,H) if not branch else (H,2*H-1)
                    assert lo<=U<hi and lo<=V<hi
                    v0,v1=(p-U)%r,(v-V)%r
                    w0,w1=(q-near(U,r))%r,(t-near(V,r))%r
                    s=(w0-v1)%r
                    assert (v1+w1-v0-w0)%r==H
                    if H>=8 and a and b and not (a==b==h//2) and ((2*s)%H in (0,H-2)):
                        continue
                    G=[(2*(near((u-v0)%r,r)+w0)+1)%h if e==0 else (2*(near((u-v1)%r,r)+w1))%h for u in range(r) for e in (0,1)]
                    candidates.append(G)
        P={a0:b0,R[1-l]:C[2],R[2]:C[1-j]}
        for G in candidates:
            assert G[a]==bo and G[ao]==b
            E=two_sheets(h,F,G,[(0,0),(1,a),(1,ao)])
            T=incidence(h,E,(set(rr),set(cc),None))
            if T is None: continue
            yield p_holes(n,R,C,[((u+a0)%n,(v+b0)%n) for u,v,w in T],P)
            break


def localized(h,L,d,f0,f1):
    Q=h//L; r=Q//2
    assert len(f0)==len(f1)==r and d%2
    di=pow(d,-1,Q)
    out=[]
    for x in range(h):
        if x%L: out.append(x); continue
        u,e=divmod((x//L*di)%Q,2)
        v=2*(f1 if e else f0)[u]+e
        out.append(L*((v*d)%Q))
    return out


def one_mixed(n,R,C):
    h=n//2
    rep=(C[0]-C[1])%h==0
    for a0,a1,a2 in permutations(R):
        for c0,c1 in (C[:2],C[:2][::-1]):
            co=C[2]
            rr=[(r-a0)%n for r in (a0,a1,a2)]
            cc=[(c-c0)%n for c in (c0,c1,co)]
            a,u,b,v=[x%h for x in (*rr[1:],*cc[1:])]
            if not a: continue
            if rep:
                # Signed coordinates: prescribed row and signed colour, free column.
                x,y=a,(-a)%h
                gshift=(-u-v-u)%h
                signed_c=set(cc)
                realC=None
            else:
                x,y=a,b
                gshift=(v-u)%h
                signed_c=None
                realC=set(cc)
            gF,gG=gcd(x,h),gcd(y,h)
            if gF==gG:
                t=h//gF
                lam=(y//gF)*pow(x//gF,-1,t)%t
                if t>=4 and lam%4!=1 and not rep: continue
                if lam%4==1 or t==2:
                    F=[lam*z%h for z in range(h)]
                else:
                    L=gF//2; r=h//(2*L); H=r//2; d=x//gF
                    F=localized(h,L,d,[sharp(i,r) for i in range(r)],[near(i,r) for i in range(r)])
            elif not rep:
                g=min(gF,gG); L=g//2; r=h//g; H=r//2
                d=((y-x)//g)%r; assert d%2
                uu=(x//g)*pow(d,-1,r)%r
                assert 1<=uu<=r-2
                U=max(0,H-uu)
                F=localized(h,L,d,[(near((i+U)%r,r)-U)%r for i in range(r)],[(near(i,r)+H-2*U-1)%r for i in range(r)])
            else:
                raise AssertionError('same valuation after signed swap')
            assert F[0]==0 and F[a]==y and gshift%2,(n,R,C,a,b,F[a],y,gshift)
            G=[(i+gshift)%h for i in range(h)]
            T=incidence(h,two_sheets(h,F,G,[(0,0),(0,a),(1,u)]),(set(rr),realC,signed_c))
            if T is None: continue
            E=[((x+a0)%n,((z if rep else y)+c0)%n) for x,y,z in T]
            yield p_holes(n,R,C,E,{a0:c0,a1:c1,a2:co})


def aligned(n,R,C):
    h=n//2
    def split(S):
        return next(((x,z) for x in sorted(S) if (x+h)%n in S for z in S-{x,(x+h)%n}),None)
    A,B=split(set(R)),split(set(C))
    if A is None or B is None: return None
    r,a=A;c,b=B
    aa=(a-r)%n;bb=(b-c)%n
    if aa%h!=bb%h:return None
    E=paired_antipodes(n,aa,bb)
    return verify(n,R,C,[((x+r)%n,(y+c)%n) for x,y in E])


def duplicate_mates(h,A,B,M,P):
    r=h//2
    Z=set(range(h))-{(a+b)%h for a,b in M.items()}
    pp=[(a+b)%h for a,b in P.items()]
    zc=Counter(z%r for z in Z); pc=Counter(p%r for p in pp)
    assert len(set(pp))==3 and zc==pc
    T=next(x for x in pc if pc[x]==2); S=next(x for x in pc if pc[x]==1)
    d=(S-T)%r
    assert d%2
    s=(d+r-1)//2; t=s-r
    # Empty and singleton rung are consecutive. On the other run alternate
    # and stay away from the single mate colour at its first rung.
    Q=next(p for p in pp if p%r==S)
    f=set()
    x=(Q+d)%h
    while x%r not in (T,S):
        x=(x+r)%h
        f.add(x)
        x=(x+d)%h
    n=2*h
    out=[]
    for a,b in M.items():
        R=(2*a, (2*(a+s)+1)%n)
        C=(2*b, (2*(b+t)+1)%n)
        out.extend(zip(R,C if (a+b)%h in f else C[::-1]))
    for a,b in P.items():
        out.append(((2*(a+s)+1)%n,(2*(b+t)+1)%n))
    return verify(n,{2*a for a in A},{2*b for b in B},out)


def reduced(n,R,C):
    if n==4:
        return verify(n,R,C,[(next(iter(set(range(n))-set(R))),next(iter(set(range(n))-set(C))))])
    E=aligned(n,R,C)
    if E is not None:return E
    if any(x%2 for x in R|C):
        return next(relative(n,R,C))[0]
    h=n//2
    A={x//2 for x in R}; B={x//2 for x in C}
    if h==4:
        r=next(iter(set(range(h))-A)); c=next(iter(set(range(h))-B))
        # Translate the normalized C4 base with holes {0,1,2}.
        u,v=(r-3)%h,(c-3)%h
        M={r:c}; P={(x+u)%h:(y+v)%h for x,y in ((0,1),(1,2),(2,0))}
        return duplicate_mates(h,A,B,M,P)
    for M,P in relative(h,A,B):
        pp=[(x+y)%h for x,y in P.items()]
        if len({p%(h//2) for p in pp})==3:
            return pair_mates(h,A,B,dict(M),P)
        if len(set(pp))==3 and len({p%(h//2) for p in pp})==2 and len({p%2 for p in pp})==2:
            return duplicate_mates(h,A,B,dict(M),P)
    raise AssertionError(('no seed',n,R,C))


def two_primitive(n,R,C):
    h=n//2
    r0,r1=sorted(R);c0,c1=sorted(C)
    aa=(r1-r0)%n; bb=(c1-c0)%n
    if aa%2 and not bb%2:
        E,P=two_primitive(n,C,R)
        return [(y,x) for x,y in E],{y:x for x,y in P.items()}
    a,b=aa%h,bb%h
    F=list(range(h))
    if not aa%2:
        assert bb%2
        G=[(i+b-a)%h for i in range(h)]
        delete=[(0,0),(1,a)]
        P={r0:c0,r1:c1}
    elif h==2:
        # Both can independently be anchored at actual difference +1.
        r=r0 if aa==1 else r1;c=c0 if bb==1 else c1
        E=[((r+x)%n,(c+x)%n) for x in (2,3)]
        return verify(n,R,C,E),None
    else:
        if a==b:
            c0,c1=c1,c0;bb=(-bb)%n;b=bb%h
        p,q,v,t=0,b//2,a//2,0
        r=h//2
        if (q-v)%2:
            G=[(2*(i+q)+1)%h if e==0 else 2*(i-v)%h for i in range(r) for e in (0,1)]
        else:
            H=r//2
            U=0;V=((v-q-H)//2)%H
            v0,v1=(p-U)%r,(v-V)%r
            w0,w1=(q-near(U,r))%r,(t-near(V,r))%r
            assert (v1+w1-v0-w0)%r==H
            G=[(2*(near((i-v0)%r,r)+w0)+1)%h if e==0 else (2*(near((i-v1)%r,r)+w1))%h for i in range(r) for e in (0,1)]
        delete=[(1,0),(1,a)]
        P={r0:c1,r1:c0}
    T=incidence(h,two_sheets(h,F,G,delete),({0,aa},{0,bb},None))
    assert T is not None
    return p_holes(n,R,C,[((x+r0)%n,(y+c0)%n) for x,y,_ in T],P)


def even_two(h,A,B,M,P):
    r=h//2
    Z=set(range(h))-{(x+y)%h for x,y in M}
    pp=[(x+y)%h for x,y in P.items()]
    assert len({z%r for z in Z})==len({p%r for p in pp})==2
    assert {z%r for z in Z}=={p%r for p in pp}
    f=set()
    for p in pp:
        x=(p+1)%h
        while x%r not in {p%r for p in pp}:
            x=(x+r)%h
            f.add(x)
            x=(x+1)%h
    n=2*h;s=r//2;t=s-r
    E=[]
    for a,b in M:
        R=(2*a,(2*(a+s)+1)%n); C=(2*b,(2*(b+t)+1)%n)
        E.extend(zip(R,C if (a+b)%h in f else C[::-1]))
    E.extend(((2*(a+s)+1)%n,(2*(b+t)+1)%n) for a,b in P.items())
    return verify(n,{2*a for a in A},{2*b for b in B},E)


def reduced_two(n,R,C):
    if any(x%2 for x in R|C):
        return two_primitive(n,R,C)[0]
    A={x//2 for x in R};B={x//2 for x in C};h=n//2
    M,P=two_primitive(h,A,B)
    if P is not None:
        return even_two(h,A,B,M,P)
    assert n==8
    r=next(x for x in R if (x+2)%n in R)
    c=next(y for y in C if (y+2)%n in C)
    E=((1,1),(3,3),(4,4),(5,6),(6,7),(7,5))
    return verify(n,R,C,[((x+r)%n,(y+c)%n) for x,y in E])


def solve(n,R,C):
    x0,y0=min(R),min(C)
    A={(x-x0)%n for x in R}; B={(y-y0)%n for y in C}
    if len(A)==2 and A==B=={0,n//2}:
        assert n>=8
        h=n//2
        E=[(x,x,(-2*x)%h) for x in range(1,h)]
        E.extend((x,1 if x==h-1 else x+1,0 if x==h-1 else (-2*x-1)%h) for x in range(1,h))
        T=incidence(h,E,(A,B,None))
        assert T is not None
        return verify(n,R,C,[((x+x0)%n,(y+y0)%n) for x,y,_ in T])
    z=gcd(n,*A,*B)
    e=z.bit_length()-1
    L=1<<(e-e%2)
    M=(reduced_two if len(A)==2 else reduced)(n//L,{a//L for a in A},{b//L for b in B})
    E=[(L*u,L*v) for u,v in M]
    h=n//2; s=h//2
    for k in range(0,e-e%2,2):
        U=1<<k
        for x in range(U,s,2*U):
            y=x+s;z=(-2*x)%h
            assert len({x,y,z})==3
            trips=[(a,a,z) for a in (x,y)]
            T=incidence(h,[t[j:]+t[:j] for t in trips for j in range(3)],(None,None,None))
            assert T is not None
            E.extend((a,b) for a,b,c in T)
    return verify(n,R,C,[((u+x0)%n,(v+y0)%n) for u,v in E])


def small_graph_table():
    tables={
        8: (-1,3,4,4,4,4,4,4),
        16: (-1,4,5,5,6,4,4,5,5,5,5,4,4,4,4,6,
             4,5,4,6,4,5,6,5,6,5,4,5,6,5,5,4,
             5,5,5,4,4,5,4,5,5,4,5,5,6,4,5,5,
             6,4,5,4,5,4,4,4,4,6,4,6,4,4,4,5)
    }
    for h,table in tables.items():
        r=h//2;H=r//2
        distances=[]
        for aa,bb,c in product(range(0,h,4),range(0,h,4),range(1,h,4)):
            if (aa+c-1-bb)%h:
                x0=y0=0
            elif bb:
                x0,y0=0,bb
            elif aa:
                x0,y0=aa,0
            else:
                distances.append(-1)
                continue
            a,b,ao,bo=(aa-2*x0)%h,(bb-2*y0)%h,(1-x0)%h,(c-y0)%h
            p,q,v,t=a//2,bo//2,ao//2,b//2
            U=0;V=((v-q+t-p-H)//2)%H
            v0,v1=(p-U)%r,(v-V)%r
            w0,w1=(q-near(U,r))%r,(t-near(V,r))%r
            G=[(2*(near((i-v0)%r,r)+w0)+1)%h if e==0 else (2*(near((i-v1)%r,r)+w1))%h for i in range(r) for e in (0,1)]
            E=two_sheets(h,list(range(h)),G,[(0,0),(1,a),(1,ao)])
            buckets=defaultdict(set)
            for i,edge in enumerate(E):
                for j,x in enumerate(edge): buckets[j,x].add(i)
            assert max(map(len,buckets.values()))<=2
            reach={next(iter(v)) for (j,x),v in buckets.items() if j==2 and len(v)==1}
            level=0
            while len(reach)<len(E):
                more={i for b in reach for j,x in enumerate(E[b]) for i in buckets[j,x]}-reach
                assert more
                reach|=more
                level+=1
            distances.append(level)
        assert tuple(distances)==table
        print(h,'small projection certificates',len(table)-1,flush=True)


def stress():
    rng=Random(3109)
    small_graph_table()
    for m in range(3,11):
        n=1<<m; h=n//2
        counts=Counter(); small=[]
        for j in range(600 if m<=8 else 160):
            e=j%(m-1)
            r=rng.randrange(n);s=rng.randrange(n)
            q=n>>e
            if j%5==0 and q>=8:
                R={0,q//2,q//4}
                C={0,q//4,2*rng.randrange(q//2)+1}
            elif j%7==0 and q>=8:
                R={0,q//2,2*rng.randrange(q//2)+1}
                C={0,q//2,2*rng.randrange(q//2)+1}
            else:
                R=set(rng.sample(range(q),3)); C=set(rng.sample(range(q),3))
            R={(r+(x<<e))%n for x in R}; C={(s+(x<<e))%n for x in C}
            solve(n,R,C)
            counts[e]+=1
        print(n,dict(counts),sum(counts.values()),flush=True)
    from itertools import combinations
    for m in range(3,11):
        n=1<<m;h=n//2
        # One row gap representative per valuation, then every column gap.
        count=0
        for i0 in range(m):
            for b in range(1,h+1):
                solve(n,{0,1<<i0},{0,b}); count+=1
        prints=[(1<<i,1<<j) for i,j in combinations(range(m),2)]
        for a,b in prints:
            solve(n,{1,(1+a)%n},{3,(3+b)%n}); count+=1
        print(n,'two-hole',count,flush=True)


if __name__=='__main__':
    stress()
