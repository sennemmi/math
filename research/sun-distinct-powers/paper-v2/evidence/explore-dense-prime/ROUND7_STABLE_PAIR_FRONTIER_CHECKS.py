#!/usr/bin/env python3
"""Exact analytic endpoints and small diagram stability independent replays."""
from fractions import Fraction as F
from itertools import product
from random import Random
from ROUND7_THRESHOLD_397_CHECKS import lg, below

D0 = F(6, 59)
G0 = 2 * D0
theta0, omega0, z0 = F(0), F(14, 37), F(13, 118)
lambda0 = G0-F(1, 8)
eq_r = 1-6*G0-D0+4*z0-4*omega0*lambda0
eq_u = F(1, 4)-G0-F(3, 4)*D0+omega0*lambda0
loss_r3 = F(1, 2)-2*G0-D0/2-D0/3
loss_f = F(1, 2)-2*G0
loss_q = (1+omega0)*lambda0/2-z0/4
j_coeff = loss_q+z0-G0
loss_v = (1+omega0/2)*lambda0+D0/12
loss_e = F(1, 8)+D0/4+omega0*lambda0-3*z0/2
assert eq_r == eq_u == 0
assert z0 == lambda0+D0/6+omega0*lambda0/2
assert min(loss_r3, loss_f, loss_q, loss_v, loss_e) >= F(1, 120) and j_coeff < 0
assert F(1, 4)+D0/2-G0 > 0
assert (F(1, 4)-F(3, 2)*D0)/2 > F(1, 21)
assert 3*(F(1, 4)+D0/2)+G0 < F(6, 5)
assert 6*D0+F(6, 5) < 2 and D0 < F(1, 8)
blend = F(1, 2200)
assert 6*blend < (1-blend)/360
assert blend/21 == F(1, 46200)

EPS = F(1, 500000)
D, G, X = D0+EPS, G0+3*EPS, EPS
L, C, a = F(4100000), 6_000_000, F(3, 2_000_000)
lo, hi = lg(L)
l2, h2 = lg(2)
mu, a_minus = G/2-D, (1-6*D)/16
assert F(1, 46200)-10*EPS > a > 0 and a_minus > X
assert C*l2-lg(F(101,100))[1] > L
assert (F(1,2)-D)*L > lg(101)[1] and F(1,2)-D > F(1,4)
assert 2*X*L > 2*lg(F(147,100))[1]+hi
assert D*L > lg(332400)[1]+F(3,2)*hi
assert G*L > 6*hi and (1-G)*L > 6*hi
assert F(19,100)*L>6*hi and D+G<F(1,2)-F(19,100) and 2*G<1-F(19,100)
assert below(F(1313,75)/F(495,1000),mu*L)
assert 10/L**5+8/L**2<lo/(F(375,2)*L)
assert F(4,3)*lo*(F(1,2)-F(495,1000)-F(1,250))>F(1,160)
assert 32/L**5+6/L**2+h2+F(99,100)/4<1 and (L+h2)/(3*L)<F(34,100)
assert L**5/160>L+lg(400)[1] and L**6>L+lg(200)[1]
assert F(7,2)*(F(171,100)+5*hi) < F(38,100)*L
assert F(38,100)/F(996,1000)+F(3,10**5)<F(2,5)
assert F(38,100)/2+F(1,10**5)<F(2,5)*l2
assert (1-F(1,10**9))*(L-1)>F(996,1000)*L
assert below(2*10**9*L**5,L) and below(300000*L**4,(F(1,2)-D)*L)
assert 32*L**4*(L+lg(100)[1]) < L**8/40320
assert 3*h2+F(5,2)+F(1,64)<lg(100)[0]
assert (F(1,4)-F(3,2)*D-X)*L>lg(10000)[1]
assert a_minus*L > lg(10**6)[1]
rho=F(22,100)
assert a*L > lg(100/rho)[1]
assert F(4,10000)+4*sum(F(12*j*j,10**6)**j for j in range(2,8))+4*rho**8/(1-rho)<F(1,1000)

# Finite sanity checks, not used to prove any universal comparison.
def parts(xs):
    if not xs:
        yield ()
        return
    j, *xs = xs
    for p in parts(xs):
        yield ((j,),)+p
        for k in range(len(p)):
            yield p[:k]+((j,)+p[k],)+p[k+1:]


def marked(r):
    for p in parts(list(range(r))):
        for s in product(*[(False,True) if len(t)>1 else (False,) for t in p]):
            yield tuple(zip(p,s))


def incidence(r, P, Q):
    rows=P+Q
    labels=[[None]*r for _ in range(2)]
    for i,dim in [(0,P),(1,Q)]:
        for k,b in enumerate(dim, 0 if not i else len(P)):
            for u in b:
                labels[i][u]=k
    links=[set() for _ in rows]
    opens=set()
    for a,b in zip(*labels):
        if a is None and b is not None: opens.add(b)
        if a is not None and b is None: opens.add(a)
        if a is not None and b is not None: links[a].add(b);links[b].add(a)
    unseen=set(range(len(rows)))
    closed=[]
    while unseen:
        start=next(iter(unseen)); stack=[start]; comp=set()
        while stack:
            k=stack.pop()
            if k in comp: continue
            comp.add(k);stack+=list(links[k]-comp)
        unseen-=comp
        if not comp & opens:
            closed.append(len(set().union(*(set(rows[i]) for i in comp))))
    return len(rows)-len(closed),closed


def info(r, T):
    good=[tuple(B for B,g in P if g) for P in T]
    bad=[tuple(B for B,g in P if not g) for P in T]
    sig=[r-2*len(good[i])-len(bad[i]) for i in range(3)]
    w=sum(sig[:2]); ss=sum(len(B)==1 for B in bad[2]); b=sum(map(len,bad))
    R3=sum(len(B)-2 for B in T_blocks(T[2]) if len(B)>=2)
    P=2*r-sum(len(B)==2 for p in good for B in p)
    P-=sum((not g and len(B) in [1,2,3]) or (g and len(B)==3) for p in T for B,g in p)
    P-=sum(not g and len(B)==4 for B,g in T[2])
    h,d,cs=F(0),0,[]
    for k in (0,1):
        rr,c=incidence(r,good[k],good[2]); cs+=c
        ff,_=incidence(r,good[k]+bad[k],good[2]); d+=ff-rr; h+=F(r,2)-rr
    x=r-len(good[0])-len(good[1]); ff=d-(h+x-w)
    s=-h/2+F(sum(sig),2)+F(d+ss,4)
    e=-s+D0*(b-F(d+ss,2))+G0*P
    return dict(w=w,r3=R3,f=ff, s=s,e=e,h=h,d=d,b=b,ss=ss,P=P,sg=sum(sig), C=len(cs), C2=cs.count(2))


def T_blocks(P): return [B for B,_ in P]


def simplify(T):
    out=[]; q=0
    for k,PP in enumerate(T):
        p=[]
        for B,g in PP:
            if len(B)>=3 or (k<2 and not g and len(B)==2):
                p.extend(((i,),False) for i in B);q+=len(B)
            else: p.append((B,g))
        out.append(tuple(p))
    return out,q


def randompart(r, rng):
    p=[]
    for j in range(r):
        k=rng.randrange(len(p)+max(1,r//3))
        if k>=len(p): p.append([j])
        else: p[k].append(j)
    return tuple((tuple(B),len(B)>1 and rng.randrange(2)==1) for B in p)


def check(r,T):
    gs=[{frozenset(B) for B,g in p if g and len(B)==2} for p in T]
    if set.intersection(*gs): return False
    u=info(r,T); T0,q=simplify(T); v=info(r,T0)
    assert q<=3*(u['w']+u['r3']) and v['w']==v['r3']==0
    assert abs(u['d']-v['d'])<=2*q and abs(u['f']-v['f'])<=6*q
    assert u['h']<=v['h'] and u['sg']>=v['sg'] and u['b']<=v['b']
    assert 0<=u['P']-v['P']<=q and 0<=v['ss']-u['ss']<=q
    assert u['e']-v['e']<=F(6,5)*q
    pp=sum(g for _,g in T0[2]); W=r-2*pp
    U=sum(not g for p in T0[:2] for _,g in p)
    assert v['C']-v['C2']<=v['f'] and v['C2']<=pp
    assert U>=2*v['C2']-4*v['f']
    assert v['e']<=-(F(1,4)-F(3,2)*D0)*(pp+W)+D0*v['f']
    defect=u['w']+u['r3']+u['f']
    assert u['e']<=-F(r,21)+6*defect
    if u['P']>=0:
        assert u['e']<=-defect/360 and u['e']<=-F(r,46200)
    return True


if __name__=='__main__':
    n=0
    for r in range(1,5):
        ps=list(marked(r))
        n+=sum(check(r,T) for T in product(ps,repeat=3))
    rng=Random(16059)
    for _ in range(2500):
        r=rng.randrange(5,25)
        n+=check(r,[randompart(r,rng) for _ in range(3)])
    print(f"All exact endpoints passed; {n} diagram replay cases passing the no-common-pair condition; δ={D}; K=2^{C}.")
