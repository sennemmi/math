#!/usr/bin/env python3
"""Finite verification of the odd-index reduction plus the odd-base t=2 routes."""
from collections import defaultdict
from itertools import permutations
from math import gcd

from ROUND7_ODD_INDEX_TRANSFER_CHECKS import transfer


def odd_antipodal(h, c):
    q=2*h
    if c%2:
        u=c
        f=lambda r:r+1 if r<h else r
    else:
        u=c//2
        if u%2==0:
            u+=h
        f=lambda r:1 if r==1 else h+1 if r==h-1 else h if r==h+1 else r+1 if r<h else r
    assert gcd(u,q)==1
    return [(u*r%q,u*f(r)%q) for r in range(1,q) if r!=h]


def lift(h, R, C, lam, path):
    q=2*h
    assert len(path)==h and len(set(path))==h
    assert path[-1]==R%h and lam*path[0]%h==C%h
    t=[(i,lam*i%h) for i in range(1,h)]
    t += [(u,lam*v%h) for u,v in zip(path,path[1:])]
    target=defaultdict(list)
    for i,(u,v) in enumerate(t):
        for label,value,slot in ((0,u,0),(1,v,1),(2,(u+v)%h,2)):
            target[label,value].append(3*i+slot)
    free=(3,0)
    graph=defaultdict(list)
    need={free:0}
    for (kind,value),edges in target.items():
        assert len(edges)<=2
        key=(kind,value)
        if kind<2:
            holes=(0,R) if kind==0 else (0,C)
            ok=[b for b in (0,1) if value+b*h not in holes]
            assert len(ok)==len(edges)
            need[key]=ok[0] if len(ok)==1 else 1
        elif len(edges)==1:
            key=free
        else:
            need[key]=1
        for e in edges:
            i,slot=divmod(e,3)
            tri=(4,i)
            graph[tri].append((key,e))
            graph[key].append((tri,e))
            u,v=t[i]
            need[tri]=(u+v)//h
    prev={free:None}
    visit=[free]
    for a in visit:
        for b,e in graph[a]:
            if b not in prev:
                prev[b]=(a,e)
                visit.append(b)
    assert len(visit)==len(need)==len(graph)
    bits=[0]*(3*len(t))
    for v in reversed(visit[1:]):
        u,e=prev[v]
        bits[e]=need[v]
        need[u]^=need[v]
    return [(a+bits[3*i]*h,b+bits[3*i+1]*h) for i,(a,b) in enumerate(t)]


def primitive(h,R,C):
    q=2*h
    a,d=R%h,C%h
    assert gcd(a,d,h)==1
    if h==3:
        rows=set(range(q))-{0,R}
        cols=set(range(q))-{0,C}
        for Y in permutations(sorted(cols)):
            E=list(zip(sorted(rows),Y))
            if len({(r+c)%q for r,c in E})==q-2:
                return E,"C6"
        raise AssertionError("C6 base")
    if a==0:
        return odd_antipodal(h,C),"opposite"
    if d==0:
        return [(c,r) for r,c in odd_antipodal(h,R)],"opposite"
    flip=False
    if d in (a,(-a)%h):
        if d!=a:
            C=(-C)%q
            flip=True
        d=a
        lam=(-2)%h
        e=a*pow(2,-1,h)%h
        if h%3:
            D=(-3*e)%h
            start=(-e)%h
            path=[(start+j*D)%h for j in range(h)]
            route="equal-unit"
        else:
            n=h//3
            seq=[(start+step*i)%h for start,step in ((0,-3),(1,-6),(2,-3)) for i in range(n)]
            seq=[(a+e*v)%h for v in seq]
            path=seq[1:]+seq[:1]
            route="three-block"
    else:
        for D1 in (C,(-C)%q):
            DD=D1%h
            opts=[s for s in range(1,h) if gcd(s,h)==1 and gcd(1+s,h)==1 and gcd(DD-s*a,h)==1]
            if opts:
                flip=D1!=C
                C=D1
                d=DD
                lam=opts[0]
                break
        else:
            raise AssertionError("no CRT slope")
        start=d*pow(lam,-1,h)%h
        D=(start-a)%h
        path=[(start+j*D)%h for j in range(h)]
        route="primitive-CRT-slope"
    F=lift(h,R,C,lam,path)
    if flip:
        F=[(r,(c-C)%q) for r,c in F]
    return F,route


def all_odd(h,R,C):
    g=gcd(R%h,C%h,h)
    if g==h:
        E,route=[],"both-opposite"
    else:
        E,route=primitive(h//g,R//g,C//g)
    return (E if g==1 else transfer(2*h//g,g,E)),route,g


def main():
    counts=defaultdict(int)
    for h in range(3,43,2):
        q=2*h
        G=set(range(q))
        for R in range(1,q):
            for C in range(1,q):
                F,route,g=all_odd(h,R,C)
                assert len(F)==q-2
                assert {r for r,_ in F}==G-{0,R}
                assert {c for _,c in F}==G-{0,C}
                assert len({(r+c)%q for r,c in F})==q-2
                counts[route]+=1
                counts['odd-index expansions']+=g>1
    print(dict(sorted(counts.items())))


if __name__=="__main__":
    main()
