#!/usr/bin/env python3
"""Direct small projection, anchoring, connectedness, shell and kernel audit."""
from collections import Counter, defaultdict, deque
from itertools import combinations, product
from random import Random


def valuation(x):
    assert x
    return (x & -x).bit_length()-1


def pinned_f(x,r):
    h=r//2
    x%=r
    if x<h:return x
    return h if x==r-1 else x+1


def pinned_alt(x,r):
    h=r//2
    if not x%2:return x//2
    return r-1 if x==1 else h+x//2-1


def projection(h,F,G,removed):
    E=[(x,F[x],(x+F[x])%h) for x in range(h)]
    E.extend((x,G[x],(x+G[x])%h) for x in range(h))
    assert len(set(F))==len(set(G))==h
    for i in range(3):
        assert Counter(e[i] for e in E)==Counter({x:2 for x in range(h)})
    R=[e for i,e in enumerate(E) if i not in removed]
    blocks=defaultdict(list)
    for i,e in enumerate(R):
        for c,x in enumerate(e):
            blocks[c,x].append(i)
    S=[b[0] for (c,x),b in blocks.items() if c==2 and len(b)==1]
    reach=dict.fromkeys(S,0)
    queue=deque(S)
    while queue:
        v=queue.popleft()
        for c,x in enumerate(R[v]):
            for w in blocks[c,x]:
                if w not in reach:
                    reach[w]=reach[v]+1
                    queue.append(w)
    assert len(reach)==len(R),(h,F,G,removed,reach)
    return max(reach.values())


def formula_small(h,a,b,c):
    av=1
    if (a+c-av-b)%h==0:
        if b:
            c,b=(c-b)%h,(-b)%h
        elif a:
            av,a=(av-a)%h,(-a)%h
        else:
            return None
    r=h//2; H=r//2
    p,q,v,t=a//2,(c-1)//2,(av-1)//2,b//2
    U=0;V=(-(q-v-(t-p)+H)//2)%H
    assert (q-v-(t-p)+H)%2==0
    u0,z0=p-U,q-pinned_f(U,r)
    u1,z1=v-V,t-pinned_f(V,r)
    G=[(2*(pinned_f(x//2-(u1 if x%2 else u0),r)+(z1 if x%2 else z0))
        +(1-x%2))%h for x in range(h)]
    assert G[a]==c and G[av]==b
    return projection(h,list(range(h)),G,[0,h+a,h+av])


def finite_tables():
    want=[
        [(None,3),(4,4),(4,4),(4,4)],
        [(None,4,5,5),(6,4,4,5),(5,5,5,4),(4,4,4,6),
         (4,5,4,6),(4,5,6,5),(6,5,4,5),(6,5,5,4),
         (5,5,5,4),(4,5,4,5),(5,4,5,5),(6,4,5,5),
         (6,4,5,4),(5,4,4,4),(4,6,4,6),(4,4,4,5)]
    ]
    for h,table in zip([8,16],want):
        got=[tuple(formula_small(h,a,b,c) for c in range(1,h,4))
             for a,b in product(range(0,h,4),repeat=2)]
        assert got==table,(h,got)
    print("exact table replicated: 7+63 formula boards, no physical-board enumeration")


def anchoring():
    checked=0; types=Counter()
    for h in [32,64,128,256]:
        for a0,b0,do in product(range(0,h,2),repeat=3):
            # WLOG even points before anchor choice are 0, a0 and 0, b0.
            seen=[]
            for alpha,beta in product((0,a0),(0,b0)):
                D=(beta-alpha)%h
                a=(a0-2*alpha)%h
                b=(b0-2*beta)%h
                delta=(b0-a0+do-3*D)%h
                distinct=(a0-b0+do+D)%h!=0
                if distinct and (a==0 or b==0 or a==b==h//2 or delta%(h//2)):
                    seen.append((D,a,b,delta))
            if not seen:
                assert a0==b0==do==0
            else:
                D,a,b,delta=seen[0]
                if a and b and (a!=h//2 or b!=h//2):
                    types['normal']+=1
                else:
                    types['special']+=1
            checked+=1
    print("anchor projected difference triples",checked,dict(types))


def mixed_F(h,a,b):
    ja,jb=valuation(a),valuation(b)
    if ja==jb:
        if (b>>jb)%4 != (a>>ja)%4 and (h>>ja)>2:
            b=(-b)%h
        lam=next(z for z in range(1,h,4) if z*a%h==b)
        return [(lam*x)%h for x in range(h)],b
    j=min(ja,jb);L=2**(j-1)
    norm=((b-a)>>j)%(h//L)
    unit=L*norm; v=pow(norm,-1,h//L)
    ap=(a//L)*v%(h//L)
    bp=(b//L)*v%(h//L)
    r=h//(2*L);H=r//2
    w=ap//2
    assert bp==(ap+2)%(h//L) and 1<=w<=r-2
    U=max(0,H-w)
    F=[]
    for x in range(h):
        if x%L:
            F.append(x);continue
        i=x//L*v%(h//L)
        i,par=divmod(i,2)
        y=pinned_f(i,r)+H-2*U-1 if par else pinned_f(i+U,r)-U
        F.append(unit*(2*y+par)%h)
    assert F[0]==0 and F[a]==b
    return F,b


def opposed_col_F(h,a):
    if a==h//2:return list(range(h))
    j=valuation(a);L=2**(j-1); unit=a//(2*L)
    norm=pow(unit,-1,h//L)
    r=h//(2*L)
    F=[]
    for x in range(h):
        if x%L:F.append(x);continue
        i,par=divmod(x//L*norm%(h//L),2)
        y=pinned_f(i,r) if par else pinned_alt(i,r)
        F.append(L*unit*(2*y+par)%h)
    assert F[0]==0 and F[a]==(-a)%h
    return F


def mixed():
    checked=0
    rng=Random(519782)
    for h in [4,8,16,32,64,128,256,512]:
        if h<=16:
            configurations=product(range(2,h,2),range(2,h,2),range(1,h,2),range(0,h,2))
        else:
            configurations=((rng.randrange(2,h,2),rng.randrange(2,h,2),
                             rng.randrange(1,h,2),rng.randrange(0,h,2))
                            for _ in range(600))
        for a,b,e,x in configurations:
            G=[(y+e)%h for y in range(h)]
            F,b=mixed_F(h,a,b)
            expected = ((0,a+b,(x+G[x])%h))
            assert len({c%h for c in expected})==3 or a==b==h//2
            projection(h,F,G,[0,a,h+x])
            # Swapped-coordinate version checks accessibility from *free
            # virtual column* labels by transposing the two in the check.
            F=opposed_col_F(h,a)
            # Pass alternate triples directly: F/G claim full degrees, etc.
            E=[(y,F[y],(y+F[y])%h) for y in range(h)]
            E.extend((y,G[y],(y+G[y])%h) for y in range(h))
            rem={0,a,h+x}
            es=[(r,c,z) for i,(r,c,z) in enumerate(E) if i not in rem]
            ind=defaultdict(list)
            for i,edge in enumerate(es):
                for j,z in enumerate(edge):ind[j,z].append(i)
            reach={ls[0] for (j,z),ls in ind.items() if j==1 and len(ls)==1}
            queue=list(reach)
            for i in queue:
                for j,z in enumerate(es[i]):
                    for nbr in ind[j,z]:
                        if nbr not in reach:reach.add(nbr);queue.append(nbr)
            assert len(reach)==len(es)
            checked+=2
    print("one-side marked projection graphs",checked,"(regular/opposed)")


def two_layers():
    checked=0
    for h in [2**j for j in range(3,13)]:
        for j in range(0,h.bit_length()-3,2):
            expected={i for i in range(1,2*h) if valuation(i) in (j,j+1)}
            actual=[set(),set(),set()]
            for x in range(1,h//2):
                if valuation(x)!=j:continue
                xx=x+h//2
                z=(-2*x)%h
                E=[(x,x,z),(x,z,x),(z,x,x),(xx,xx,z),(xx,z,xx),(z,xx,xx)]
                # Tiny exact bit elimination. Left columns are 18 half-edge bits.
                equations=[(7<<(3*t),sum(edge)//h%2) for t,edge in enumerate(E)]
                for c in range(3):
                    for u in (x,xx,z):
                        equations.append((sum(1<<(3*t+c) for t,edge in enumerate(E)
                                              if edge[c]==u),1))
                rows={}
                for mask,col in equations:
                    while mask:
                        i=mask.bit_length()-1
                        if i not in rows:rows[i]=(mask,col);break
                        rm,rc=rows[i]; mask^=rm;col^=rc
                    else:assert col==0
                bits=0
                for i,(mask,col) in sorted(rows.items()):
                    if ((bits&mask).bit_count()^col)&1:bits|=1<<i
                for t,edge in enumerate(E):
                    out=[u+h*((bits>>(3*t+c))&1) for c,u in enumerate(edge)]
                    assert sum(out)%(2*h)==0
                    for c,u in enumerate(out):
                        assert u not in actual[c]
                        actual[c].add(u)
                checked+=1
            assert actual==[expected]*3
    print("pair-shell exact 18-bit systems",checked)


def small_odd_index_inputs():
    def solve(n,A,B):
        def rec(R,C,Z):
            if not R:return True
            def legal(x):
                return [(y,1<<((x+y)%n)) for y in C if not(Z>>(x+y)%n&1)]
            x,X=min(((x,legal(x)) for x in R),key=lambda z:len(z[1]))
            return any(rec(R-{x},C-{y},Z|z) for y,z in X)
        return rec(set(range(n))-set(A),set(range(n))-set(B),0)
    cases=0
    for n in [6,12]:
        for t in [1,2,3]:
            holes=set()
            for A in combinations(range(n),t):
                holes.add(min(tuple(sorted((x-a)%n for x in A)) for a in A))
            for A,B in combinations(sorted(holes),2):
                assert solve(n,A,B)
                cases+=1
            for A in holes:
                assert solve(n,A,A)
                cases+=1
    print("independently positive C6/C12 base orbits (only separate translations/swap):",cases)


if __name__=="__main__":
    finite_tables()
    anchoring()
    mixed()
    two_layers()
    small_odd_index_inputs()
