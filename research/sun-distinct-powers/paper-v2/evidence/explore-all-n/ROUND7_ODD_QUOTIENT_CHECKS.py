#!/usr/bin/env python3
"""Exact odd quotient tree certificates. No random search is needed for certification."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
import json
from math import gcd, isqrt
from pathlib import Path
from random import Random

EXPECTED={11:(26,35,325),13:(35,55,595),17:(57,104,1596),19:(70,141,2415),
          23:(100,230,4950),29:(155,433,11935),31:(176,524,15400)}


def norm(s,g):
    return min(tuple(sorted((x-y)%g for x in s)) for y in s)


def reps(g,t,no_cluster=False):
    return sorted({norm(s,g) for s in combinations_with_replacement(range(g),t)
                   if not no_cluster or len(set(s))>1})


def orbit(r,c,g):
    return {tuple(sorted((norm(tuple(u*x for x in r),g),norm(tuple(u*y for y in c),g))))
            for u in range(1,g) if gcd(u,g)==1}


def layout(g,r,c,l,b,k):
    assert gcd(l,g)==gcd(l+1,g)==1
    R,C=Counter(r),Counter(c)
    jlab=[(l*i+b)%g for i in range(g)]
    D=[max(1,R[i],C[jlab[i]]) for i in range(g)]
    A=[i for i in range(g) for _ in range(D[i]-R[i])]
    B=[i for i in range(g) for _ in range(D[i]-C[jlab[i]])]
    assert len(A)==len(B)
    assert 0<=k<len(B)
    B=B[k:]+B[:k]
    F=[(i+l*j)*pow(1+l,-1,g)%g for i,j in zip(A,B)]
    assert all(v<=D[i] for i,v in Counter(F).items())
    V=[(0,i) for i in A if D[i]==1]+[(1,i) for i in B if D[i]==1]
    M=[tuple(int((side,i)==(0,a) or (side,i)==(1,b))-
             int(D[z]==1 and i==z) for side,i in V) for a,b,z in zip(A,B,F)]
    return D,jlab,A,B,F,V,M


def peel(M, cols):
    """An independent unit-pivot check: each pivot column is supported in one row."""
    left=set(range(len(M)))
    cols=set(range(cols))
    piv=[]
    while left:
        for j in sorted(cols):
            a=[i for i in left if M[i][j]]
            if len(a)==1:
                i,=a
                assert abs(M[i][j])==1
                left.remove(i);cols.remove(j);piv.append((i,j))
                break
        else:
            raise AssertionError("no remaining unit pivot")
    return piv


def solve(M,cols,rhs,piv):
    z=[0]*cols
    for i,j in reversed(piv):
        z[j]=M[i][j]*(rhs[i]-sum(x*y for x,y in zip(M[i],z)))
    assert [sum(x*y for x,y in zip(row,z)) for row in M]==rhs
    return z


def verify_table(c4=False):
    name="ROUND7_C4_QUOTIENT_CERTS.json" if c4 else "ROUND7_ODD_QUOTIENT_CERTS.json"
    path=Path(__file__).with_name(name)
    W={int(g):L for g,L in json.loads(path.read_text()).items()}
    expected=EXPECTED|{5:(7,7,21),7:(12,14,66)} if c4 else EXPECTED
    assert W.keys()==expected.keys()
    for g, rows in sorted(W.items()):
        assert g>2 and all(g%d for d in range(2,isqrt(g)+1))
        U=reps(g,3,True)
        spectra=set(product(U,U))
        spectra={tuple(sorted(x)) for x in spectra}
        seen=set()
        for r,s,c,d,l,b,k in rows:
            R=(0,r,s); C=(0,c,d)
            assert norm(R,g)==R and R in U and norm(C,g)==C and C in U
            if c4:
                assert not any(R.count(i)==C.count((l*i+b)%g)==2 for i in range(g))
            E=orbit(R,C,g)
            assert not E&seen
            seen |= E
            _,_,_,_,_,V,M=layout(g,R,C,l,b,k)
            P=peel(M,len(V))
            solve(M,len(V),[2+i*i-3*i for i in range(len(M))],P)
        assert seen==spectra
        assert (len(U)+1,len(rows),len(seen))==expected[g]
        tag=" (C4-safe)" if c4 else ""
        print(f"index={g:2}{tag}: {len(rows):4} exact quotient orbit witnesses; {len(seen):5} transpose-normalized mixed pairs",flush=True)
    return W


def onehole(n,a,b):
    assert n%2==0
    u=n//2
    out={}
    for x in range(n-1):
        y=x if x<u else x+1
        out[(x+a-(n-1))%n]=(y+b-u)%n
    return out


def validate(n,R,C,out):
    X=set(range(n))
    assert set(out)==X-set(R)
    assert len(out)==len(set(out.values())) and set(out.values())==X-set(C)
    assert len({(i+j)%n for i,j in out.items()})==len(out)
    return out


@lru_cache(maxsize=None)
def core(n,R,C):
    if len(R)==1:
        return validate(n,R,C,onehole(n,R[0],C[0]))
    A=set(range(n))-set(R)
    B=set(range(n))-set(C)
    allowed=[]
    for i in range(n):
        allowed.append(sorted(B,key=lambda j:(j!=i,(j-i)%n,j)))
    out={}
    used=set()
    def dfs():
        if not A:return True
        options={i:[j for j in allowed[i] if j in B and (i+j)%n not in used]
                 for i in sorted(A)}
        x=min(options,key=lambda i:(len(options[i]),i))
        A.remove(x)
        for y in options[x]:
            z=(x+y)%n
            B.remove(y);used.add(z);out[x]=y
            if dfs():return True
            B.add(y);used.remove(z);del out[x]
        A.add(x)
        return False
    if dfs():return validate(n,R,C,out)
    return None


def finite_bases():
    """Prove optional finite group bases by exhaustive symmetry classes, using witnesses."""
    for n in (4,6,8,12,16):
        for t in (2,3):
            U={norm(x,n) for x in combinations(range(n),t)}
            seen=set()
            good=0
            bad=[]
            for r,c in sorted(product(U,U)):
                e=tuple(sorted((r,c)))
                if e in seen:continue
                seen|=orbit(r,c,n)
                if core(n,r,c) is None:bad.append(e)
                else:good+=1
            assert len(seen)==len(U)*(len(U)+1)//2
            if n==4 and t==2: assert bad==[((0,2),(0,2))]
            else: assert not bad,(n,t,bad)
            print(f"base C{n:2}, {t} holes: {good:3} orbit witnesses, {len(bad)} impossible",flush=True)


def lift(g,n,R,C,chart):
    """Actual representation check; use quotient charts plus handful of exact finite cores."""
    r,s,c,d,l,b,k=chart
    D,J,A,B,K,V,M=layout(g,(0,r,s),(0,c,d),l,b,k)
    q=g*n
    RX=[sorted(x for x in R if x%g==i) for i in range(g)]
    CY=[sorted(y for y in C if y%g==J[i]) for i in range(g)]
    Q=set(range(q))
    X={};Y={}; Z={};out={}
    def inner(i,H,L,put=True):
        board=core(n,tuple(sorted(x//g for x in H)),tuple(sorted(y//g for y in L)))
        assert board is not None
        F={i+g*x:J[i]+g*y for x,y in board.items()}
        if put:out.update(F)
        return sorted({(i+J[i]+g*v)%q for v in range(n)}-{(x+y)%q for x,y in F.items()})
    for i in range(g):
        nx=D[i]-len(RX[i]); ny=D[i]-len(CY[i])
        XX=[u for u in range(i,q,g) if u not in RX[i]]
        YY=[v for v in range(J[i],q,g) if v not in CY[i]]
        X[i]=XX[:nx];Y[i]=YY[:ny]
        if n==4 and D[i]==2:
            legal=next((list(x),list(y)) for x in combinations(XX,nx) for y in combinations(YY,ny)
                       if core(n,tuple(sorted(u//g for u in (*RX[i],*x))),
                                 tuple(sorted(v//g for v in (*CY[i],*y)))) is not None)
            X[i],Y[i]=legal
        if D[i]>1:
            Z[i]=inner(i,RX[i]+X[i],CY[i]+Y[i])
        else:
            u,=RX[i]+X[i];v,=CY[i]+Y[i]
            Z[i]=[(u+v+q//2)%q]
    E=[]; rhs=[]
    for i,j,a in zip(A,B,K):
        u=X[i].pop(0);v=Y[j].pop(0);z=Z[a].pop(0)
        r0=(z-u-v)%q
        assert r0%g==0
        rhs.append(r0//g);E.append((i,j,a,u,v,z))
        # Save the base position of a variable exactly when its only cross edge consumes it.
        if D[i]==1:X[i].append(u)
        if D[j]==1:Y[j].append(v)
    assert all(not X[i] and not Y[i] for i in range(g) if D[i]>1)
    S={a:y*g for a,y in zip(V,solve(M,len(V),rhs,peel(M,len(V))))}
    for i in range(g):
        if D[i]==1:
            u,=RX[i]+[((u+S.get((0,i),0))%q) for u in X[i]]
            v,=CY[i]+[((v+S.get((1,i),0))%q) for v in Y[i]]
            inner(i,[u],[v])
    for i,j,a,u,v,z in E:
        u=(u+S.get((0,i),0))%q;v=(v+S.get((1,j),0))%q
        assert (u+v-z-S.get((0,a),0)-S.get((1,a),0))%q==0
        assert u not in out and v not in out.values()
        out[u]=v
    assert set(out)<=Q
    validate(q,R,C,out)


def group_replay(W,n_values=(6,8,16)):
    rng=Random(42251)
    count=0
    for g,charts in sorted(W.items()):
        for n, row in product(n_values,charts):
            u,v,w,z,*_=row
            def concrete(T):
                return {i+g*j for i,m in Counter(T).items() for j in rng.sample(range(n),m)}
            lift(g,n,concrete((0,u,v)),concrete((0,w,z)),row)
            count+=1
    print(f"actual independently validated group matchings: {count}")


def main():
    W=verify_table()
    U=verify_table(c4=True)
    finite_bases()
    group_replay(W)
    group_replay(U,(4,))


if __name__=="__main__":
    main()
