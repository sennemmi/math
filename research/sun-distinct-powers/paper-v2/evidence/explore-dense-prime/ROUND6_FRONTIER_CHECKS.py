#!/usr/bin/env python3
"""Exact arithmetic checks for the Round 6 Fourier calibrations."""
from fractions import Fraction as F
from itertools import product
from math import gcd


def ln_unit(x, terms=40):
    assert 1 <= x <= 2
    y = (x-1)/(x+1)
    a = sum((2*y**(2*j+1)/F(2*j+1) for j in range(terms)), F(0))
    err = 2*y**(2*terms+1)/(F(2*terms+1)*(1-y*y))
    return a,a+err


def logarithm(x):
    x=F(x)
    assert x>=1
    j=0
    while x>2:
        x/=2
        j+=1
    a,b=ln_unit(x)
    c,d=ln_unit(F(2))
    return a+j*c,b+j*d


def check_calibration(C, delta, L, eps):
    L=F(L)
    gamma=F(7,1000)
    mu=gamma/2-delta
    l2,u2=logarithm(2)
    lL,uL=logarithm(L)
    c=(1-12*delta)/68
    assert l2>F(693,1000) and u2<F(694,1000)
    assert (C-1)*l2>L
    assert (gamma*L)>6*uL and (1-gamma)*L>6*uL
    assert delta*L/2 > 4*u2+uL/2
    assert delta*L > 34*u2+3*uL/2
    assert delta*L>F(3,2)
    assert (F(1,2)-delta)*L>6*uL
    assert 4*(2+5*uL)/L<F(1,48)
    assert mu*L > logarithm(F(24,11)*L)[1] and mu*L>1
    assert 10/L**4+F(11,2)+8/L+F(1,3)<2*lL/3
    assert (L+u2)/(3*L)<F(34,100)
    assert 32/L**5+11/L+6/L**2+u2<1
    assert 3*u2/L<eps and c-2*gamma-eps>F(1,16000)
    assert c>F(14,1000) and c*L>215*u2 and L/16000>u2
    print(f"C={C}, L0={int(L)}, delta={delta}, mu={mu}: "
          f"certified seam lower bound ≈{float(delta*L-34*u2-3*uL/2):.6f}, "
          f"large-r margin ≈{float(c-2*gamma-eps):.8f}")


def pairings(points):
    if not points:
        yield ()
        return
    a,*rest=points
    yield from pairings(rest)
    for b in rest:
        for P in pairings([t for t in rest if t!=b]):
            yield ((a,b),)+P


def rank(A):
    A=[[F(t) for t in row] for row in A]
    r=0
    for j in range(len(A[0]) if A else 0):
        piv=next((i for i in range(r,len(A)) if A[i][j]),None)
        if piv is None:
            continue
        A[piv],A[r]=A[r],A[piv]
        for i in range(r+1,len(A)):
            if A[i][j]:
                c=A[i][j]/A[r][j]
                A[i]=[a-c*b for a,b in zip(A[i],A[r])]
        r+=1
    return r


def check_rank():
    N=0
    for r in range(1,7):
        P=list(pairings(list(range(r))))
        for U,V in product(P,repeat=2):
            a={i:j for e in U for i,j in (e,e[::-1])}
            b={i:j for e in V for i,j in (e,e[::-1])}
            S=sum(a[i]!=b[i] for i in a.keys()&b.keys())
            A=[[int(i in e) for i in range(r)] for e in U+V]
            assert 4*rank(A)>=2*(len(U)+len(V))+S
            N+=1
    return N


def check_interval():
    N=0
    for k in (32,33,37):
        for d in range(3*k+1,3*k+20):
            for r in range(d):
                I={(r+i)%d for i in range(k)}
                if any(gcd(z,d)!=1 for z in I):
                    continue
                for a in range(2,d-1):
                    if gcd(a,d)==1:
                        assert 8*len(I & {a*z%d for z in I})<=7*k
                        N+=1
    return N


def companion(d, x):
    return ((x << 1) & ((1 << d)-1)) ^ (3 if x >> (d-1) else 0)


def check_F2_templates():
    N=0
    for d in range(2,7):
        G=range(1<<d)
        T=lambda x: companion(d,x)
        def clear(i,a,x):
            return x ^ (a ^ (1 << i)) if (x >> i) & 1 else x
        for a,b in product(G[1:], repeat=2):
            if a==b:
                continue
            i=(a & -a).bit_length()-1
            c=clear(i,a,b)
            o=c & ~(1<<i)
            assert o
            j=(o & -o).bit_length()-1
            idx=[i,j]+[k for k in range(d) if k not in (i,j)]
            def coord(x):
                x=clear(j,c,clear(i,a,x))
                return sum(((x >> k) & 1) << pos for pos,k in enumerate(idx))
            f=[coord(x) for x in G]
            assert len(set(f))==len(G) and f[a]==1 and f[b]==2
            fi=[0]*len(G)
            for x in G:
                fi[f[x]]=x
            L=[fi[T(f[x])] for x in G]
            assert L[a]==b and L[0]==0
            assert len(set(L))==len({x^L[x] for x in G})==len(G)
            N+=1
        if d>=3:
            L=[T(x) for x in G]
            assert {L[x] for x in (1,2,3)}=={2,4,6}
        if d>=4:
            L=[T(T(x)) for x in G]
            assert {L[x] for x in (1,2,3)}=={4,8,12}
            assert len(set(L))==len({x^L[x] for x in G})==len(G)
    return N


def check_global_cycle_threshold():
    k0=3734
    cutoff=55
    A=2*sum((F(1,max(a,b))-F(1,cutoff)
             for a in range(1,cutoff) for b in range(1,cutoff)
             if gcd(a,b)==1),F(0))
    assert A==F(1057562534074574157622,16294579238595022365)
    c,rho=F(35827,10**6),F(189306,10**6)
    assert (1+F(k0-1,cutoff)+A)/k0<c
    assert c*F(k0,k0-1)<rho*rho
    y=F(17,5)
    risk=(1+y/(k0*(k0-1)))*(1+y*rho)**2*(1+y*c)**2/y
    assert risk<1
    exponent=66450
    a=F(47463,2000)
    assert (k0-2)**(2*a.denominator) < 2**a.numerator
    assert exponent-1>2800*a and 23<a
    ell=2801
    s=k0-1-ell
    assert s==932 and s<ell
    assert 3*s+F(ell,ell-1)+F(k0-1,2**23)<2800
    assert exponent>2*20000
    print(f"Global threshold 2^{exponent}: exact clique margin ≈{float(1-risk):.8f}; "
          f"cycle length≥{ell}, outside columns≤{s}.")


def check_board_constants():
    g=F(1,2**10)
    eta=F(1,2**14)
    alpha=2*eta
    dfrac=F(98,100)
    L=6900
    assert g**5+10*g*g <= g/2
    assert 1-g/2 > dfrac
    assert (1-alpha)**2*(1-3*g/8)-F(9,1000)*g/(1-g) > dfrac
    assert (1-alpha)**2/8 > F(12,1000)
    assert 100_000 < 2**68*L
    assert 2**68*L**2 > 320_000_000 and 2**34 > 40_000
    assert eta*(1-g)/(8*2**9)>F(1,2**27)
    assert F(160,512)<F(1,2)
    assert F(64**2,160)>25
    assert F(64,2**12)<F(2,100)
    # 1/sqrt(.98) < 102/100, and L^(3/2) ≥ L.
    assert F(102,100)**2*dfrac>1
    assert F(102,100)*(F(2**13,L)+64)+F(9,L)<2**7
    print("Exact endpoint checks for degree slack, variance, nibble loss and repair budget passed.")


if __name__=="__main__":
    check_calibration(20000,F(11,4000),13800,F(1,6500))
    check_calibration(43000,F(31,10000),29500,F(1,14000))
    print("Exact rational ranks on pairs of partial matchings:",check_rank())
    print("Finite modular interval/ratio checks:",check_interval())
    print("Two-hole pairs checked in elementary 2-groups:",check_F2_templates())
    check_global_cycle_threshold()
    check_board_constants()
