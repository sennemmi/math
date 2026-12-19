#!/usr/bin/env python3
"""Independent v2 replay; constructive/algebraic claims are proved in the report."""
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial, gcd, comb, isqrt, prod
from itertools import product, combinations, combinations_with_replacement, permutations
from collections import Counter
from pathlib import Path
from ast import literal_eval

SOURCE=Path(__file__).resolve().parent.parent/"explore-all-n"
from random import Random
import argparse


@lru_cache(None)
def ln2_bounds():
    return local_log(Q(2))


def local_log(x):
    # log x = sum (1-1/x)^i/i; tail bounded by a geometric series.
    u = 1-Q(1)/x
    assert 0 <= u <= Q(1,2)
    term, acc = u, Q(0)
    for j in range(1,65):
        acc += term/j
        term *= u
    return acc, acc+term/(65*(1-u))


@lru_cache(None)
def log_bounds(x):
    x = Q(x)
    if x<1:
        a,b=log_bounds(1/x)
        return -b,-a
    i = x.numerator.bit_length()-x.denominator.bit_length()
    i = max(i,0)
    if x<2**i:
        i-=1
    a,b=local_log(x/(2**i))
    c,d=ln2_bounds()
    return a+i*c,b+i*d


def low(x): return log_bounds(Q(x))[0]
def high(x): return log_bounds(Q(x))[1]
def exp_gt(a,x): return a > high(x)


def power_tail(r, x):
    # Sum_{j>=r} j x^j obtained by differentiating the geometric tail.
    return x**r*(r-(r-1)*x)/(1-x)**2


def e_upper(x, n=32):
    x=Q(x)
    return sum(x**j/factorial(j) for j in range(n))+x**n/factorial(n)/(1-x/(n+1))


def poly_budgets(delta,gamma,theta,om,z,four=False):
    L=gamma-Q(1,8)
    M=L+theta*delta/4
    p=(1-theta)*delta
    Vslack=L+(2-5*theta)*delta/12+om*M/2-z
    Eslack=Q(1,8)+(1-2*theta)*delta/4+om*M-3*z/2
    Qslack=(1+om)*M/2-z/4
    R=1-6*gamma-p+4*z-4*om*M
    T=Q(1,2)-2*gamma-delta/2-p/(3 if four else 2)
    F=Q(1,2)-2*gamma
    U=Q(1,4)-gamma-(3+theta)*delta/4+om*M
    assert 0<=delta/2<=2*L<=gamma and 0<=theta<=1 and 0<=om<=1
    assert 0<=p<=gamma and 0<=z<=gamma and min(Vslack,Eslack,Qslack)>=0
    return (R,T,F,U),(Vslack,Eslack,Qslack,z-gamma+Qslack)


def midpoint_check(L, delta, gamma, case):
    mu=gamma/2-delta
    assert mu>0 and gamma*L>6*high(L) and gamma*L>6
    assert (1-gamma)*L>6*high(L) and (1-gamma)*L>6
    assert exp_gt((Q(1,2)-delta)*L,101)
    # B0 <= (1+2*1.01)k^delta, making all inherited logs (8),(9) valid.
    assert high(Q("3.02"))+delta*L<L/8 and high(Q(101,100))<L/100
    if case in ("old431","old397"):
        c=Q("6") if case=="old431" else Q(13,3)
        div=280 if case=="old431" else 250
        let=1200 if case=="old431" else 1000
        eta_low=Q(4,3)*low(L)/L
        assert (1-gamma)/3>Q(1,4)
        assert exp_gt(mu*L,4*Q("1.01")*c/Q(".495"))
        assert 10/L**5+8/L**2<eta_low/div
        assert Q(1,2)-Q(".495")-Q(1,div)>=Q(1,let)
        assert eta_low/let>1/(160*L)
        assert Q(1,3)*(1+high(Q(101,100))/L)<Q(".34")
        assert 32/L**5+6/L**2+high(2)+Q(".99")/4<1
        assert (Q(1,2)-Q(".34"))*4*low(L)>2
        rate=1
    else:
        # Exact coefficient ratios in the recurrence and Gamma-moment term.
        assert Q(3,5)*(1-L**-4)>1/Q("1.3")**2
        assert (1-L**-4)*Q("1.01")**2>1
        assert Q(".1")<=gamma<=Q(".2") and 4*low(L)*Q(".6")>2
        eta_low=Q(16,9)*low(L)/L
        if case=="log358":
            assert exp_gt(mu*L,Q("3.61")*Q("1.01")/(Q(".495")*low(Q(45,29))))
            hole=Q("6.06")/Q("3.61")*Q(".495")*high(Q(5,3))
        else:
            assert exp_gt(mu*L,Q("3.61")*Q("1.01")*Q(45,16)/Q(".495"))
            hole=Q(".99")*Q(".4")
        assert Q("6.06")<2*Q("3.61")
        assert 11/L**5+8/L**2<eta_low/300
        assert (Q(1,2)-Q(".495")-Q(1,300))*eta_low>1/(160*L)
        assert Q(4,9)*(1+high(Q(101,100))/L)<Q(".445")
        rate=Q(1,12) if case=="log358" else Q(1,8)
        assert Q(".055")*4*low(L)-(33/L**5+6/L**2+high(2)+hole)>rate
    assert exp_gt(L**5/160-L,400) and exp_gt(rate*L**6-L,200)


def high_check(L,delta,j,c,b,group_loss):
    gap=Q(1,2)-delta
    h=1+high(Q(101,100)*j)+5*high(L)
    tiny=Q(1,10**9)
    assert exp_gt(L, j*L**5/tiny)
    assert (1-tiny)*(1-1/L)>b
    assert Q(7,2)*h<c*L and L>5
    assert exp_gt(gap*L,151500*L**4) and gap*L>4
    assert exp_gt(L,32*L**4*(L+high(100))) and L>6
    if j==3:
        assert c/j+Q(".00001")<Q(1,8)  # older, weaker log Q>=m/3
    else:
        assert c/j+Q(".00001")<group_loss*low(2)
    assert c/b+Q(".00003")<group_loss
    assert (Q(1,2)-group_loss)*(Q(1,3) if j==3 else low(2))>Q(1,32)


def bias_common(L,delta,gamma,xi,lowbias):
    assert exp_gt((Q(1,2)-delta)*L,101)
    assert exp_gt(2*xi*L,lowbias**2*L) and 2*xi*L>1
    if lowbias==Q("1.47"):
        assert (Q(".707")**2<Q(1,2) and Q(".922")**2<(1+Q(".707"))/2
                and Q(".98")**2<(1+Q(".922"))/2)
        assert high(32)<Q("3.5")
        assert Q("1.425")**2>2*(1+Q("3.5")/240)
        assert Q(50,49)*Q("1.425")+3/(Q("1.4")*240)<lowbias
        assert L>=240 and Q("1.4")**2<2
    assert exp_gt(Q(".19")*L,L**6) and Q(".19")*L>6
    assert Q(1,2)-delta-gamma>Q(".19") and 1-2*gamma>Q(".19")
    assert e_upper(Q(9)/L**6)-1 < Q(".001")
    assert e_upper(Q(1,2))<2
    assert exp_gt((Q(1,4)-Q(3,2)*delta-xi)*L,10_000)


def rank_check(L,d,g,xi,theta,om,z,short_r,short_base,rho,limit,mid=None):
    r,t,f,u=poly_budgets(d,g,theta,om,z)[0]
    amin=(1-6*d)/16
    a=min(r/6,t/6,f/4,u/3,amin)
    assert a>0 and 0<xi<min(theta*d/2,amin)
    v=Q(11,25)
    loss=2-3*(high(1/v)+v+v*v+2*v**3/3)
    assert a*L+loss>high(1/rho)
    assert exp_gt(amin*L,short_base) and e_upper(2)<Q(15,2)
    short=4*sum(Q((j+1)**3*factorial(j)**2,short_base**j) for j in range(2,short_r))
    medium=0
    if mid:
        om,z,rr=mid
        coeff=poly_budgets(d,Q(".15"),theta,om,z)[0]
        am=min(*(x/y for x,y in zip(coeff,(6,6,4,3))),amin)
        assert am*L+loss>high(1/rr)
        assert exp_gt(Q(".15")*L,1024)
        medium=30*power_tail(short_r,rr)
        short_r=1024
    total=Q(".0004")+short+medium+30*power_tail(short_r,rho)
    assert total<limit
    return a,total


def thin_check(N,L,W,S):
    # Numerical input of the direct degree/protection proof; no source imports.
    if N==431:
        a,e,cap,den,final,qfail,D,coef,nups=1101,Q(22),Q(".02"),Q(160),1102,4,Q(".98"),Q("26.25"),12
    elif N==397:
        a,e,cap,den,final,qfail,D,coef,nups=254,Q("5.076"),Q(".02"),Q("8.5"),255,1,Q(".98"),Q("6.157"),9
    elif N==371:
        a,e,cap,den,final,qfail,D,coef,nups=254,Q("5.076"),Q(".02"),Q("8.5"),255,2,Q(".92"),Q("6.368"),10
    elif N==363:
        a,e,cap,den,final,qfail,D,coef,nups=254,Q("5.076"),Q(".02"),Q("8.5"),255,2,Q(".92"),Q("3.769"),16
    else:
        a,e,cap,den,final,qfail,D,coef,nups=78,Q("5.44"),Q(".07"),Q("9.76"),79,2,Q(".92"),Q("3.234"),16
    E=min(e*e/den,e*a/8)
    assert 3*(2+Q(1,16))*(2+Q(256,255))<19
    assert exp_gt((E-3)*L,Q(19,qfail)*L) and (E-3)*L>1
    assert e/a<cap and Q(a*4096,4095)<final and exp_gt(W/2,10**6)
    assert exp_gt(W,a*a*W/D) and exp_gt(W,a*a*(W+6)/D)
    if N!=431:
        var=4*(1+cap)*(1+2*cap)/(1-Q(2,10**6))**2
        assert var<den/2 and 2/(1-Q(2,10**6))<4
    sq=Q("1.02") if D==Q(".98") else Q("1.043")
    assert sq*sq*D>1
    omitted=sq*(final/L+e/(2 if N<=363 else 1))+nups/L
    assert omitted<coef
    if N>=397:
        eta,beta,shrink,irange,p,nu,bits=Q(1,256),Q(1,7),Q(".037"),Q(".033"),Q("5.45"),30,38
        ml,l,u,step,tau=Q(".98"),Q(".9"),Q("1.1"),Q(".05"),15
        assert (1-2*eta)**2*(1-3*beta/256)-shrink/255>Q(".98")
        assert (1-2*eta)**2*(Q(1,2)-3*beta)>shrink+irange
    else:
        eta,beta,shrink,irange,p,nu,bits=Q(1,50),Q(10,109),Q(".1251"),Q(".0811"),Q("4.94"),27,40
        ml,l,u,step,tau=Q(".9179"),Q(".9075"),Q("1.01"),Q(".005"),21
        assert (1-2*eta)**2*(1-3*beta/256)-shrink/255>Q(".92")
        assert (1-2*eta)**2*(Q(1,2)-3*beta)>shrink+irange
        assert 3*2*eta+Q(".0001")+Q(".005")==shrink
        assert 2*2*eta+Q(".0001")+Q(".001")==irange
        assert 2*eta+Q(1,256000)<Q(1,20)
    assert (1-2*eta)**2*(Q(254,255)-Q(1,100000))>ml and exp_gt(W,400000)
    uh=Q("1.01") if N>=397 else Q(1)
    assert min((ml*(step-step*step)-l*step)/32,(u*step-uh*(step+step*step))/32)>Q(1,2**tau)
    assert (4+eta)*u/l**2<p
    assert Q(255,256)*eta**2*beta**2 > Q(1,2**(bits-tau))
    assert Q(255,256)*eta*beta*S/nu>coef
    assert Q(S**2,2**bits)*L**3>3*L+high(1600)
    assert S*S*L>100000 and S*S*L**2>320000000
    assert S>40000 and Q(2,25)/S<Q(".0001")
    assert Q(255,256)*eta*beta*S*L>256*Q("2.7")*p
    assert 2*Q("2.7")*p/nu/(1-Q(1,256))<low(Q("2.7"))
    # The general proper-board tail does not use the 19k^2 bound.
    A,e0,E0,st=(1301,26,Q(169,40),1302) if N==431 else (301,6,Q(72,17),302)
    assert e0/A<Q(".02") and e0*A/8>E0 and exp_gt(W, Q(A*A)*W/Q(".98"))
    assert exp_gt((E0-4)*W,27*W) and (E0-4)*W>1
    assert exp_gt(W/2,4096) and Q(A*4096,4095)<st
    assert Q("1.02")*(st/W+e0)+9/W<32
    return omitted


def assembly(N,L,W,donor):
    g=Q(1,256); B=16000; pool=2**70
    assert N*low(2)-high(Q(101,100))>L and (N-6)*low(2)>W
    assert 4096*donor**4+1<2**N and 4096*B**4+1<pool and (2*pool)**2<2**N
    spare=Q(".001")-Q(137,donor)-Q(2*pool,donor)
    assert spare>0 and spare**2*64*donor>4
    assert Q(".001")+Q(1,113)+Q(1,64)<Q(".026")
    assert Q(".026")*Q(B,B-1)<Q(".162")**2
    y=Q("3.4")
    assert (1+y/(B*(B-1)))*(1+y*Q(".026"))**2*(1+y*Q(".162"))**2<y
    assert g**5+10*g*g<g/2 and 24*g<Q(".1")
    for a,x,j in ((1,2**32*1024*(W+6)**2,2),(1,2**80*6000*W,1),
                  (Q(1,2),2**72*2560*(2*W)**2,2),(1,2**23*W/Q(".98"),1)):
        assert a*W>j and exp_gt(a*W,x)


def audit_1():
    rows = [
        (431,"298.73","294",1418000,104,".0760357 .1781233 .0188211 .495062 .3295596 .0604158",256,25000,".943",".044",None,"old431"),
        (397,"275.16","271",332400,96,".076829 .1795764 .011608 .302182 .3551 .0684282",250,10600,".931",".044",None,"old397"),
        (371,"257.14","252",94200,89,".0769142 .177403 .0122898 .319576 .3656684 .0656848",8,5700,".95",".001",".6874027 .0382818 .1","linear371"),
        (363,"251.59","247",55800,87,".0763995 .1768936 .0125175 .32769 .3652478 .0648153",8,4900,".955",".001",".6794894 .0379217 .11","linear371"),
        (358,"248.13","243",47900,85,".0767659 .1762564 .0126641 .329945 .3704678 .0641644",8,4200,".96",".001",".6809208 .037908 .11","log358"),
    ]
    for N,L,W,S,D,p,r,b,x,t,m,case in rows:
        L,W=Q(L),Q(W); d,g,xi,theta,om,z=map(Q,p.split()); rho=Q(x)
        bias_common(L,d,g,xi,Q(16) if N==431 else Q("1.47"))
        midpoint_check(L,d,g,case)
        hc={431:(".36",".996",".375"),397:(".38",".996",".4"),
            371:(".41",".996",".45"),363:(".41",".996",".45"),358:(".42",".995",".45")}
        high_check(L,d,3 if N==431 else 2,*map(Q,hc[N]))
        amin,total=rank_check(L,d,g,xi,theta,om,z,r,b,rho,Q(t),None if not m else tuple(map(Q,m.split())))
        (th)=thin_check(N,L,W,S)
        assert d*L>high(S)+Q(3,2)*high(L) and d*L>Q(3,2)
        assembly(N,L,W,2**D)
        print(f'[1] 2^{N}: a>={float(amin):.9g}; residual<{float(total):.9g}; thinning coefficient<{float(th):.9g}')



def direct_rank(rows, r):
    # Sparse integer row subtraction, not the connected-component formula.
    A=[[int(j in row) for j in range(r)] for row in rows]
    h=0
    for j in range(r):
        piv=next((i for i in range(h,len(A)) if A[i][j]),None)
        if piv is None:
            continue
        A[h],A[piv]=A[piv],A[h]
        for i in range(h+1,len(A)):
            if A[i][j]:
                z,w=A[h][j],A[i][j]
                A[i]=[z*b-w*a for a,b in zip(A[h],A[i])]
        h+=1
    return h


def blocks0(r):
    if r==0:
        yield ()
    else:
        for v in blocks0(r-1):
            yield v+((r-1,),)
            for i,b in enumerate(v):
                yield v[:i]+(b+(r-1,),)+v[i+1:]


def graph_closed(P,M,r):
    # Compute support closure by alternating unions. No incidence-matrix ranks used.
    unseen=set(range(r))
    closed=[]
    while unseen:
        x=min(unseen)
        c={x}
        while True:
            nxt=c.union(*(set(b) for b in P+M if c.intersection(b)))
            if nxt==c:
                break
            c=nxt
        unseen-=c
        if c<=set().union(*map(set,P)) and c<=set().union(*map(set,M)):
            closed.append(c)
    return closed


def graph_data(box):
    r=sum(map(len,box[0][0]+box[0][1]))
    (P,B),(Q0,D3),(M,E3)=box
    if set(b for b in P if len(b)==2)&set(Q0)&set(M):
        return None
    d=sum(direct_rank(U+M+F0,r)-direct_rank(U+M,r) for U,F0 in ((P,B),(Q0,D3)))
    h=r-sum(direct_rank(U+M,r) for U in (P,Q0))
    xyw=[Q(r,2)-len(U) for U,F0 in box]
    sigma=[r-2*len(U)-len(F0) for U,F0 in box]
    x,y,w=xyw[0]+xyw[1],xyw[2],sigma[0]+sigma[1]
    b=sum(len(F0) for U,F0 in box)
    nS=sum(len(v)==1 for v in E3)
    R3=sigma[2]-len(E3)+nS
    ell=sum(len(v)>2 for v in M)
    # Force exact fraction for half of h, which is an integer.
    s0=-Q(h,2)+Q(sum(sigma),2)+Q(d+nS,4)
    C1,C2=graph_closed(P,M,r),graph_closed(Q0,M,r)
    C=C1+C2
    assert h==-r+x+2*y+len(C)
    A=sum(sum(map(len,U))-sum(map(len,Ci)) for U,Ci in ((P,C1),(Q0,C2)))
    T=sum(len(v)==3 for v in C)
    close2=sum(len(v)==2 for v in C)
    P3=sum(len(v)==2 for v in M)
    R=3*Q(r,4)-(x+y+ell)/2+Q(w,2)-len(C)
    F=d-(h+x-w); U=2*x-w; V=4*R+T-w
    Pg=sum(len(v)-2 for v in P+Q0); Pg3=sum(len(v)-2 for v in M)
    assert V==w-Pg+A+2*(P3-close2)+sum(len(v)-4 for v in C if len(v)>=5)
    J=sum(len(v)==3 for v in P+Q0)-T
    small_bad=sum(len(v)==1 for v in B+D3)
    long_front=sum(len(v)>=3 for v in P+Q0)
    E0=small_bad-(U-w+long_front)
    qp=Pg-T
    assert min(R,R3,F,U,V,qp,E0,J)>=0 and A<=V and J<=min(qp,V-Q(2,3)*A)
    assert s0>=Q(r,16)+y/8 and r<=6*R+6*R3+4*F+3*U
    assert 4*s0==r+w-len(C)+F+R3 and V>=A
    assert 2*d>=small_bad-Q(A,3)-2*ell+T
    assert d>=2*y-Pg3-Q(3,4)*A-2*R+V/2+Q(qp,2)+U/2
    # Fixed-good-pair, fixed-bad-single, fixed-bad-pair, fixed-triple, then third bad four.
    Wcnt=sum((len(v) in (2,3)) for U,F0 in box for v in U)+sum(
        len(v)<=3 or (i==2 and len(v)==4) for i,(U,F0) in enumerate(box) for v in F0)
    Pwr=2*r-Wcnt
    d0=Q(6,59); e0=-s0+d0*(b-Q(d+nS,2))+2*d0*Pwr
    qbad0=w+R3+F
    assert e0<=-qbad0/360
    return e0,(w,R3,F),C,close2,P3,U,d,b,nS,Pwr


def graph_audit():
    rng=Random(1027)
    records=[]
    for n in range(1,5):
        mark=[]
        for P in blocks0(n):
            for word in product(*((0,) if len(v)==1 else (0,1) for v in P)):
                mark.append(tuple(tuple(v for v,i in zip(P,word) if i==j) for j in (1,0)))
        records.extend(product(mark,repeat=3))
    for _ in range(1800):
        n=rng.randrange(2,16)
        arr=[]
        for _ in range(3):
            parts={}
            for i in range(n):
                parts.setdefault(rng.randrange(n),[]).append(i)
            bad=[]; good=[]
            for v in parts.values():
                (good if len(v)>1 and rng.randrange(2) else bad).append(tuple(v))
            arr.append((tuple(good),tuple(bad)))
        records.append(tuple(arr))
    valid=0
    for box in records:
        a=graph_data(box)
        if a is None:
            continue
        valid+=1
        new=[]; qb=0
        for i,(good,bad) in enumerate(box):
            nb=tuple(v for v in bad if len(v)<=(2 if i==2 else 1))
            ng=tuple(v for v in good if len(v)==2)
            touched=tuple(v for v in good if v not in ng)+tuple(v for v in bad if v not in nb)
            qb+=sum(map(len,touched))
            new.append((ng,nb+tuple((j,) for v in touched for j in v)))
        b=graph_data(tuple(new)); assert b is not None
        E,(w,R3,F),_,_,_,_,d,_,S3,P=a
        f,(_,_,Fb),C,C2,P3,U,db,_,S3b,Pb=b
        r=sum(map(len,box[0][0]+box[0][1]))
        assert qb<=3*(w+R3)
        assert Fb<=F+6*qb and 0<=P-Pb<=qb and 0<=S3b-S3<=qb and abs(d-db)<=2*qb
        assert len(C)-C2<=Fb and C2<=P3 and U>=2*C2-4*Fb
        assert f<=-Q(r,21)+Q(6,59)*Fb
        assert E<=f+Q(6,5)*qb and E<=-Q(r,21)+6*(w+R3+F)
        assert E <= -Q(r,46200)
    return valid



def rank_intermediate_audit():
    # Recompute intermediate endpoint move derivatives exactly. All recipes
    # below are polynomials of degree <=2 in the perturbation e.
    def poly(f):
        b,a1,a2=f(Q(0)),f(Q(1)),f(Q(2))
        c=(a2-2*a1+b)/2
        return b,a1-b-c,c
    def section3(e):
        d,g,t=Q(3,34)-e,Q(3,17)-e,Q(1,3)
        l=g-Q(1,8); L=l+t*d/4
        z=Q(3,4)*(l-(2*t+1)*d/12)
        return 1-6*g-(1-t)*d+4*z, Q(1,4)-g-(3+t)*d/4, z,L
    assert section3(Q(0))[2:]==(Q(1,34),Q(1,17))
    assert poly(lambda e:section3(e)[0])==(0,Q(49,12),0)
    assert poly(lambda e:section3(e)[1])==(0,Q(11,6),0)
    def former(base,e,T,om):
        d,g=base-e,2*base-e
        l=g-Q(1,8); L=l+T*d/4
        z=Q(3,4)*(l+(2-5*T)*d/12+om*L/2)
        return (1-6*g-(1-T)*d+4*z-4*om*L,Q(1,2)-2*g-d/2-(1-T)*d,
                Q(1,4)-g-(3+T)*d/4+om*L,z,L)
    def s4(e): return former(Q(1,11),e,e,Q(0))
    assert s4(Q(0))[3]==Q(19,352)
    assert poly(lambda e:s4(e)[1])==(0,Q(7,2)+Q(1,11),-1)
    assert poly(lambda e:s4(e)[2])==(0,Q(7,4)-Q(1,44),Q(1,4))
    def s5(e): return former(Q(9,97),e,Q(1,9),Q(6,49))
    assert s5(Q(0))[3:]==(Q(11,194),Q(49,776))
    for i,x in enumerate((Q(3389,882),Q(61,18),Q(1457,882))):
        assert poly(lambda e:s5(e)[i])==(0,x,0)
    def last(base,e,T,om,j):
        d,g=base-e,2*base-e
        l=g-Q(1,8);L=l+T*d/4
        z=l+(2-5*T)*d/12+om*L/2
        return (1-6*g-(1-T)*d+4*z-4*om*L,Q(1,2)-2*g-d/2-(1-T)*d/j,
                Q(1,4)-g-(3+T)*d/4+om*L,z,L)
    def s6(e):return last(Q(13,129),e,Q(1,13),Q(10,27),2)
    assert s6(Q(0))==(0,0,0,Q(9,86),Q(27,344))
    assert all(poly(lambda e:s6(e)[i])[1]>0 for i in range(3))
    def s7(e):return last(Q(6,59),e,e,Q(14,37),3)
    rr=poly(lambda e:s7(e)[0]); uu=poly(lambda e:s7(e)[2])
    d0=Q(6,59); om=Q(14,37)
    assert rr==(0,2+(1-2*d0)/3+2*om*(1-d0/4),Q(2,3)+om/2)
    assert uu==(0,1+(3-d0)/4-om*(1-d0/4),(1-om)/4)


def audit_2():
    rank_intermediate_audit()
    d,g,t,V,z=Q(6,59),Q(12,59),Q(0),Q(14,37),Q(13,118)
    losses,extras=poly_budgets(d,g,t,V,z,True)
    assert losses==(0,Q(1,118),Q(11,118),0)
    assert extras==(0,Q(7,472),Q(25,944),-Q(63,944))
    cut=(1+V/2)*(g-Q(1,8))+d/12
    assert cut>Q(1,120) and min(losses[1:3]+extras[1:3])>Q(1,120)
    assert (Q(1,4)-3*d/2)/2>Q(1,21)
    assert Q(1,4)-3*d/2>0
    assert 6*d+Q(6,5)<2 and 3*(Q(1,4)+d/2)+g<Q(6,5)
    blend=Q(1,2200); assert blend*6<(1-blend)/360
    e=Q(1,500000); D,G,X=d+e,g+3*e,e
    a=Q(3,2000000)
    assert blend/21-10*e>a>0
    L=Q(4100000); S=332400
    assert 6000000*low(2)-high(Q(101,100))>L
    bias_common(L,D,G,X,Q("1.47"))
    midpoint_check(L,D,G,"old397")
    high_check(L,D,2,Q(".38"),Q(".996"),Q(".4"))
    assert D*L>high(S)+Q(3,2)*high(L) and D*L>Q(3,2)
    short=(1-6*D)/16
    assert short>X and exp_gt(short*L,10**6)
    rho=Q(".22")
    assert 3*high(2)+Q(5,2)+Q(1,64)<low(100)
    assert exp_gt(a*L,100/rho)
    assert Q(".0004")+4*sum(Q(12*j*j,10**6)**j for j in range(2,8))+4*rho**8/(1-rho)<Q(".001")
    four = [
        (22500,15575,".101 .2025019 .0099 .37834 .1086269 .000489"),
        (38000,26319,".1012 .202697 .0062 .378793 .1090474 .000300"),
        (56000,38796,".1014 .2030015 .0044 .37838 .1094938 .000209"),
        (112000,77612,".1015 .2031008 .0024 .378626 .1097129 .000110"),
        (220000,152472,".1016 .2032513 .0014 .378447 .109939 .000059"),
    ]
    for N,L,p in four:
        D,G,T,U,Z,X=map(Q,p.split()); L=Q(L)
        assert N*low(2)-high(Q(101,100))>L
        co,_=poly_budgets(D,G,T,U,Z,True)
        a=min(*(x/w for x,w in zip(co,(6,6,4,3))),(1-6*D)/16-X)
        assert 0<X<T*D/2 and exp_gt(a*L,Q(10000,99))
        assert D*L>high(1400000)+Q(3,2)*high(L)
        bias_common(L,D,G,X,Q(16)); midpoint_check(L,D,G,"old431")
        high_check(L,D,3,Q(".36"),Q(".996"),Q(".375"))
        # Uniform small-r bound, retaining all the real negative exponent.
        assert exp_gt(((1-6*D)/16-X)*L,2*12*2048**2)
        assert 4*Q(99,100)**2048*100+Q(".0625")<Q(".07")
    exact = [(46000,31800,".1 .20025",Q(1,20),Q(9,25),".1035",Q(1,3000)),
             (18000,12450,".1 .20065",Q(1,13),Q(10,27),".10346",Q(301,780000)),
             (29000,20050,".1003 .201",Q(1,13),Q(10,27),".103918",Q(199,842400)),
             (50000,34600,".1005 .201232",Q(1,13),Q(10,27),".10422",Q(71989,526500000))]
    for N,L,p,T,U,Z,claim in exact:
        D,G=map(Q,p.split()); X=Q(".001"); L=Q(L)
        assert N*low(2)-high(Q(101,100))>L
        co,_=poly_budgets(D,G,T,U,Q(Z))
        a=min(*(x/w for x,w in zip(co,(6,6,4,3))),(1-6*D)/16-X)
        assert a>=claim and 0<X<T*D/2 and exp_gt(a*L,Q(9800,99))
        bias_common(L,D,G,X,Q(16)); midpoint_check(L,D,G,"old431")
        high_check(L,D,3,Q(".36"),Q(".996"),Q(".375"))
        assert exp_gt(((1-6*D)/16-X)*L,2*12*2048**2)
    gcount=graph_audit()
    print(f'[2] intermediate rank derivatives; exact frontier 4 endpoints; four-block 5 endpoints; stable 2^6000000; {gcount} finite partition diagrams')


def primes_to(lim):
    return [n for n in range(2,lim+1) if n==2 or n%2 and all(n%d for d in range(3,isqrt(n)+1,2))]


def find_rainbow(A,B,n,add=True):
    """Search and independently recheck an explicit witness (small stress boards)."""
    assert len(A)==len(B)
    row_order=tuple(A)
    B=tuple(B)
    C=[tuple((w+x if add else w*x)%n for x in B) for w in A]
    nB=len(B)
    def dfs(j,left,used):
        if not left:
            return ()
        for i,c in enumerate(C[j]):
            if left&(1<<i) and not used&(1<<c):
                ret=dfs(j+1,left^(1<<i),used|(1<<c))
                if ret is not None:
                    return (B[i],)+ret
        return None
    ret=dfs(0,(1<<nB)-1,0)
    if ret is not None:
        assert Counter(ret)==Counter(B) and len({(w+x if add else w*x)%n for w,x in zip(row_order,ret)})==nB
    return ret


def pmul(a,b,m,p):
    out=[0]*(m+1)
    for i in range(m+1):
        for j in range(m+1-i):
            out[i+j]+=a[i]*b[j]
    return [x%p for x in out]


def pper(A,J,m,p):
    """Truncated coefficients of the permanent by subset DP, no pair expansion."""
    masks={0:[1]+[0]*m}
    for sign,a in A:
        nxt={}
        vals=[[(sign**e*comb(a*e,j))%p for j in range(m+1)] for e in J]
        for mask,c in masks.items():
            for i,v in enumerate(vals):
                if not mask&(1<<i):
                    to=nxt.setdefault(mask|(1<<i),[0]*(m+1))
                    prod0=pmul(c,v,m,p)
                    for j in range(m+1): to[j]=(to[j]+prod0[j])%p
        masks=nxt
    return masks[(1<<len(J))-1]


def pinned_direct(U,V,a,b,p):
    m=len(U); r=m-1; n=r//2
    A=[(-1,0)]+[(s,(u-a)%p) for u in U if u!=a for s in (1,-1)]
    B=[(v-b)%p for v in V if v!=b]
    # Q(T)=prod(T-Y^{2v}) represented in the coefficient ring F_p[tau]/tau^(m+1).
    qs=[[1]+[0]*m]
    for v in B:
        qn=[[0]*(m+1) for u in range(len(qs)+1)]
        z=[-comb(2*v,j)%p for j in range(m+1)]
        for i,q in enumerate(qs):
            mul=pmul(q,z,m,p)
            for j in range(m+1):
                qn[i][j]=(qn[i][j]+mul[j])%p
                qn[i+1][j]=(qn[i+1][j]+q[j])%p
        qs=qn
    values=[0]*(m+1)
    for h,q in enumerate(qs):
        per=[pper(A,[z for z in range(2*m) if z!=j],m,p) for j in (2*h,2*h+1)]
        for i,v in enumerate(pmul(q,[(x+y)%p for x,y in zip(*per)],m,p)):
            values[i]=(values[i]+v)%p
    assert all(x==0 for x in values[:m])
    rhs=0; Ua=set(U)-{a}
    for S in combinations(sorted(Ua),n):
        al=[(u-a)%p for u in S]; M=[(u-a)%p for u in Ua-set(S)]
        D=sum(al)-sum(M)
        al=al+al
        for k in range(r+1):
            for I in combinations(al,k): # positions, including two labels of each u
                L=sum(I)
                rhs+=D*(-1)**k*pow(k+1,-1,p)*prod(L-v for v in B)
    rhs=rhs*(-1)**n*2**m*factorial(m)**2%p
    assert rhs==values[m]
    return rhs


def audit_3():
    harmonic=0
    for p in (3,5,7,11,13,17):
        universe=range(p)
        for b in range(1,(p+1)//2):
            # Difference kernel based on independent enumeration of the second set.
            count=sum(sum(S)%p==sum(T)%p
                      for S in combinations(universe,b)
                      for T in combinations([x for x in universe if x not in S],b))
            assert count%p==0
            h=sum(pow(i,-1,p) for i in range(1,b+1))
            rhs=(-1)**b*comb(p-b,b)*pow(p-b,-1,p)*(1-h)
            assert (count//p-rhs)%p==0
            harmonic+=1
    for p in primes_to(301):
        if p<5:
            continue
        for s in range(2,p-2):
            lo,hi=(s+1)//2,min(s,(p-1)//2)
            assert lo+1<=hi
    # Direct binomial-coefficient Krawtchouk duality and all allowed parity choices.
    ks=0
    for p in (3,5,7,11,13,17,19,23):
        for k in range(1,2*p-2):
            m=k//2
            for b in range(max(0,k-p+1),min(p-1,k)+1):
                o=m if k%2 or b%2==0 else m-1
                c=sum((-1)**j*comb(b,j)*comb(k-b,o-j)
                      for j in range(max(0,o-(k-b)),min(o,b)+1))
                assert c%p!=0 and max(o,k-o)<p
                ks+=1
    tested=0
    for p,U,V,pairs in [(5,(0,1,2),(1,2,4),list(product((0,1,2),(1,2,4)))),
                         (7,(0,1,2,3,6),(0,3,4,5,6),[(0,0),(0,3),(1,0),(1,3)]),
                         (11,(0,1,4,6,9),(2,4,5,6,8),[(1,2),(1,4),(4,2)])]:
        nonzero=sum(bool(pinned_direct(U,V,a,b,p)) for a,b in pairs)
        if p==5:
            assert nonzero
        witness=find_rainbow([x+p*i for x in U for i in range(2)],
                             [y+p*i for y in V for i in range(2)],2*p)
        assert witness is not None
        tested+=len(pairs)
    n6=0
    for a,b in combinations_with_replacement((1,2,3),2):
        A=tuple(x for x in range(6) if x not in (0,a))
        B=tuple(x for x in range(6) if x not in (0,b))
        witness=find_rainbow(A,B,6)
        assert witness
        print(f'[3b] C6 gap pair {(a,b)} rows={A} columns={witness}')
        n6+=1
    print(f'[3] {harmonic} exact harmonic counts, {ks} parity cases, {tested} independent truncated permanents, {n6} C6 endpoint types')


def ceili(N,j):
    a,b=0,N
    while a+1<b:
        mid=(a+b)//2
        if mid**j<N:
            a=mid
        else:
            b=mid
    return b


def geom_linear_audit():
    # Recompute primitive directions by shells (not the original rectangle sum).
    cut=112
    tot=Q(2)*(1-Q(1,cut+1))
    for j in range(2,cut+1):
        phi=sum(gcd(i,j)==1 for i in range(1,j))
        tot+=4*phi*(Q(1,j)-Q(1,cut+1))
    assert tot<136
    cb=Q(".0351"); rb=Q(".1874"); n=16000
    assert Q(1,n)+Q(n-1,n*(cut+1))+tot/n+Q(1,64)+Q(2,1011)<cb
    assert 1011**2<64*n and cb*Q(n,n-1)<rb**2
    y=Q(17,5)
    assert (1+y/(n*(n-1)))*(1+y*cb)**2*(1+y*rb)**2<y
    cases=0
    for d in (31,37,53,77,91,143,247,391,419):
        for k in range(3,9):
            for r in (-2,-1,0,1,5,d-12,d+2):
                if any(gcd(r+i,d)!=1 for i in range(1,k+1)):
                    continue
                for z in range(2,d):
                    if gcd(z,d)!=1:
                        continue
                    W=range(r+1,r+k+1)
                    h=sum((z*w-v)%d==0 for w in W for v in W)
                    # Direct min-infinity norm in the certified sqrt(d) box.
                    L=min(max(abs(a),abs(b))
                          for a in range(-isqrt(d),isqrt(d)+1)
                          for b in ((z*a)%d,(z*a)%d-d) if a or b
                          if abs(b)<=isqrt(d))
                    s=k-1
                    assert h<=1+Q(s,L)+Q(s*s,d)+Q(2*s*L,d)
                    cases+=1
    return cases


def square_width_audit():
    # Re-bin the normalized primitive directions; check every lower-end
    # integer pair of width slope and reduced affine step for the 1900 lemma.
    K=1900; c=Q(".0354"); rho=Q(".1883"); test=0
    low_slopes=[(i,j,max(i,abs(j))) for i in range(1,81) for j in range(-80,81)
                if j and j!=i and gcd(i,abs(j))==1]
    assert (1+Q(K-1,29))/K<c
    for L in range(1,29):
        for D in ((2,) if L==1 else range(1,2*L+1)):
            count=[0]*81
            for a,b,m in low_slopes:
                if m<L: continue
                impose=2*L*abs(a-b)+D*(a+abs(b))<=2*(K-1)
                if impose and ((D==1 and b<0) or (D>1 and (a-b)%D)):
                    continue
                count[m]+=1
            left=K-1; total=Q(1)
            for i in range(L,81):
                used=min(count[i],left)
                total+=Q(used,i)
                left-=used
            total+=Q(left,81)
            assert total/K<c, (L,D,total/K)
            test+=1
    assert c*Q(K,K-1)<rho*rho
    y=Q(17,5)
    assert (1+y/(K*(K-1)))*(1+y*c)**2*(1+y*rho)**2<y
    return test


def schedule_audit():
    H=(1899-3)**2//8; B=1899
    assert H==449352 and B*1901+H==4059351
    # old argument for the upper branch: the actual -2 orbit has order 1900.
    orbit=set(); a=1
    while a not in orbit:
        orbit.add(a); a=(-2*a)%1901
    assert 1901 in primes_to(1901) and len(orbit)==1900 and a==1
    assert sum(Q(a-1,a**3) for a in range(2,17))+Q(1,16)<Q(9,20)
    p7=primes_to(17)
    assert prod(p7+[19])==9699690
    assert prod(Q(p,p-1) for p in p7)<Q(277,50)
    N=2080000; D=N-H-5; x=Q(6,5)
    w=(2*ceili(N,3)**2,3*N*ceili(N,2)+16*N,Q(126,25)*N**2)
    v=(Q(9,20)*N,Q(9,20)*N*N,Q(9,120)*N**3)
    assert exp_gt(Q(16),4059351)
    W=sum(x**j*q*Q(B-1,D)**(j-1) for j,q in enumerate(w,4))
    C=sum(x**j*j*q*Q(B-1,D)**(j-1)/D for j,q in enumerate(v,4))
    bound=(1+Q(1,10**6))*(1+W)*(1+C)
    assert x/D<Q(1,10**6) and bound<x
    # Independent enumeration by rational slope for a tiny interval. This is
    # only an orientation/count stress test, not the reason for the bound.
    n=110; by={}
    for a in range(2,n+1):
        for b in range(1,a):
            r=Q(a,b)
            by.setdefault(r,[]).append((b,a))
    nodes={u:0 for u in (4,5,6)}
    counts={u:[0]*n for u in nodes}
    for ratio,edges in by.items():
        for triples in combinations(edges,3):
            P=set(sum(triples,()))
            u=len(P)
            assert u in nodes
            nodes[u]+=1
            for i in P:
                counts[u][i-1]+=1
    assert all(nodes[u]<=(Q(9,20)*n,Q(9,20)*n*n,Q(3,40)*n**3)[u-4] for u in nodes)
    return bound,nodes


def audit_4():
    lowq=Q(".001")
    k=2**21
    assert Q(1448)**2<k
    assert (1-Q(1,1448))**3*Q(501,500)**2>1
    assert (1-Q(1,1448))*(1-Q(1,5*k))*Q(501,500)>1
    for aa,L,sq in [(6,Q("17.5"),Q("2.45")),(64,Q("19.9"),Q(8))]:
        assert high(aa)+21*high(2)+1<L
        assert sq*sq>=aa
        assert 5*Q(501,500)*(Q(1,aa)+sq*L/1448)+Q(36,k)*(1-Q(1,1448))**-1<1
    for m,aa,c,r,eta,V,L in [(26,Q(4),Q(".30"),Q(".67"),Q(".02"),1700,Q("23.4")),
                               (31,Q(13,4),Q(".325"),Q(2,3),Q(".005"),12000,Q(27))]:
        k=2**m
        assert Q(999,1000)<1-Q(1,isqrt(k))
        assert Q(1,aa*k* (aa-Q(1,k)))<Q(".0001")
        assert 1+(m+6)*high(2)<L
        assert max(a/(c-Q(".0001")-1/a)**2 for a in (aa,Q(64)))<V
        assert L**2*V/(k*Q(".999")**2)<eta
        t=Q(".999")*k
        g=1-r-c
        assert (1-2*(c+eta)/r-eta)*t>1 and (1-2*eta-c)*t>6+4/g and g*t/2>15
    N=geom_linear_audit()
    d=square_width_audit()
    bound,p = schedule_audit()
    print(f'[4] geometric stress checks {N}; 3 linear endpoints; {d} square-width direction cases; schedule margin {float(bound):.10f}<1.2; finite path counts {p}')


def bareiss(A):
    A=[list(r) for r in A]
    n=len(A); s=1; d=1
    for k in range(n-1):
        j=next((j for j in range(k,n) if A[j][k]),None)
        if j is None: return 0
        if j!=k: A[k],A[j]=A[j],A[k]; s=-s
        a=A[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                q,t=divmod(A[i][j]*a-A[i][k]*A[k][j],d)
                assert not t
                A[i][j]=q
        d=a
    return s*A[-1][-1]


def ringmul(a,b):
    N=len(a); z=[0]*N
    for i,v in enumerate(a):
        for j,w in enumerate(b):
            h=i+j
            z[h%N]+=(1 if h<N else -1)*v*w
    return tuple(z)


def rvec(N,*terms):
    z=[0]*N
    for j,c in terms:
        z[j%N]+=c*(-1 if (j//N)%2 else 1)
    return tuple(z)


def pival(v,limit=None):
    """Exact division by 1-z in Z[z]/(z^N+1), via coefficient recurrence."""
    m=0
    while any(v) and (limit is None or m<limit) and sum(v)%2==0:
        boundary=sum(v)//2
        a=v[0]-boundary; q=[a]
        for j in range(1,len(v)):
            a+=v[j]; q.append(a)
        assert q[-1]==boundary
        v=q
        m+=1
    return m,tuple(v)


def cyclotomic_pivots(rows,exp):
    N=2**(exp-1); count=0
    for roles in combinations(range(2*N),len(rows)):
        D=[0]*N; P=[0]*N
        for s,ee in enumerate(permutations(roles)):
            c=sum(a*b for a,b in zip(rows,ee))
            jr=c%N; pm=(-1)**((c//N)%2)
            odd=sum(x>y for x,y in combinations(ee,2))%2
            P[jr]+=pm; D[jr]+=pm*(-1)**odd
        q=tuple(x-y for x,y in zip(P,D))
        h,a=pival(D,N+1); m,b=pival(P,N+1); t,c=pival(q,N+1)
        assert h>=N or not any(a)
        if len(rows)==4:
            assert m>=N or not any(b)
            assert t>N or not any(c), (roles,P,D)
        else:
            if len(set(x%4 for x in roles))==3:
                assert h==N and sum(a)%2==1
                assert m>N or not any(b)
            else:
                assert h>N or not any(a)
                assert m==N and sum(b)%2==1
        count+=1
    return count


def norm_audit():
    N=8; M=0; norms=[]; n=0
    for i in (j for j in range(1,16) if j!=8):
        for j,k in combinations((u for u in range(1,16) if u!=i),2):
            if k-j==8: continue
            a=rvec(N,(0,1),(i,1),(j,-1),(k,-1))
            matrix=list(zip(*(ringmul(a,rvec(N,(l,1))) for l in range(N))))
            b=abs(bareiss(matrix))
            assert b
            M=max(M,b)
            norms.append(b); n+=1
    assert n==1190 and M==4096
    possible={}
    for p in primes_to(M):
        if p%16!=1: continue
        powers=[]
        for b in norms:
            j=0
            while not b%p: j+=1; b//=p
            powers.append(j)
        j=max(powers)
        if j: possible[p]=j
    assert possible=={17:2,97:1,113:1,257:1,337:1}
    a=0; raw=0
    for q,r in combinations(possible,2):
        for p in primes_to(2*(q-2)):
            n=min(p,q,r)-2
            if p%8!=5 or 2*n<p:
                continue
            raw+=1
            if n<4:
                assert p==5 and n==3
                continue
            counts=Counter((pow(w,4,p),pow(w,16,q),pow(w,16,r)) for w in range(1,n+1))
            assert max(counts.values())<4
            a+=1
    assert raw==99 and a==89
    for S in ((2,3,10,11),(4,6,7,9)):
        assert len({pow(w,16,289) for w in S})>1
    for p in primes_to(350):
        if p%16!=9: continue
        x=next(u for u in range(1,p) if pow(u,4,p)==p-1)
        C=[pow(x,i,p) for i in range(8)]; sums=[(a+b)%p for a,b in combinations(C,2) if (a+b)%p]
        assert len(sums)==len(set(sums))
    return 1190,a


def binrank(seq):
    piv={}
    for x in seq:
        while x:
            j=x.bit_length()-1
            if j not in piv:
                piv[j]=x
                break
            x^=piv[j]
    return len(piv)


def bool_audit():
    def masks(point,d,deg):
        return [sum(int(a&b==b)<<i for i,a in enumerate(point))
                for b in range(1<<d) if b.bit_count()<=deg]
    t=0
    for d in range(1,5):
        for k in range(1,min(5,1<<d)+1):
            for S in combinations(range(1<<d),k):
                r=binrank(masks(S,d,1))
                assert r>=k-1 and binrank(masks(S,d,2))==k
                t+=1
    return t


def newton_audit():
    # q-binomials by the alternate Pascal recurrence, then verify the actual
    # numerator/factorization and residue in the integral cyclotomic ring.
    count=0
    for nu in range(3,7):
        N=2**(nu-1); n=2*N
        C=[]; One=rvec(N,(0,1)); Zero=rvec(N)
        for e in range(n):
            line=[]
            for j in range(e+1):
                if j in (0,e): line.append(One)
                else:
                    f=C[e-1][j]; g=ringmul(C[e-1][j-1],rvec(N,(e-j,1)))
                    line.append(tuple(x+y for x,y in zip(f,g)))
            C.append(line)
        H=One
        for j in range(n):
            if j:
                H=ringmul(H,rvec(N,(j,1),(0,-1)))
            cost=sum(v&-v for v in range(1,j+1))
            h,z=pival(H); assert h==cost and sum(z)%2==1
        numer=[One]*n
        for j in range(n):
            Hj=numer[j]
            for e in range(n):
                if e>=j:
                    assert numer[e]==ringmul(Hj,C[e][j])
                    assert sum(C[e][j])%2==comb(e,j)%2
                    count+=1
                elif e<j:
                    assert numer[e]==Zero
                numer[e]=ringmul(numer[e],rvec(N,(e,1),(j,-1)))
    for nu in range(4,120):
        r=nu-1-(nu-1).bit_length()
        assert 1<=r<=nu-2 and (r+1)*2**r<2**(nu-1)
    return count


def group_projection_checks():
    # Abstract finite Abelian quotient tests, including a noncyclic Q of order 9
    # and an odd-kernel six-point output-sharing orbit.
    got=0
    rng=Random(9723)
    for qq,ker,k in ((6,3,6),(9,5,9),(27,3,9),(12,5,12),(15,3,9)):
        for _ in range(10):
            n=qq*ker
            f=rng.sample(range(qq),3)
            if k//3>ker:
                continue
            A=tuple(v+qq*rng.randrange(ker) for v in rng.sample(range(qq),k))
            B=tuple(v+qq*i for v in f for i in rng.sample(range(ker),k//3))
            assert len({w%qq for w in A})==k and len({b%qq for b in B})<=3
            assert find_rainbow(A,B,n) is not None
            got+=1
    assert len({(u+v)%9 for u,v in zip((0,1,2),(0,1,2))})==3
    for h in range(5):
        # P_h by inclusion-exclusion over hit subsets, each subset can be selected
        # with probability 1/(k)_j, correct sign by binomial inversion.
        val=sum(((-1)**j)*(j-1)*Q(comb(h,j),prod(range(4-j+1,5))) for j in range(2,h+1))
        cb=comb(h,2)
        assert 12*val<=cb-Q(5,16)*(2*cb-h)
    return got


def audit_5():
    n0,n1=norm_audit()
    n2=bool_audit()
    n3=newton_audit()
    n4=cyclotomic_pivots((0,1,2,3),4)+cyclotomic_pivots((0,1,2),3)
    n5=group_projection_checks()
    print(f'[5] 1190 exact Bareiss norms, {n1} local small residue families, {n2} Boolean sets, {n3} integral Newton quotients, {n4} local character minors, {n5} quotient witnesses')


def Ryser(W,t=1,p=None):
    n=len(W)
    powers=[]
    for w in W:
        u=pow(w,t,p) if p else w**t
        row=[1]
        for _ in range(n-1):
            b=row[-1]*u
            row.append(b%p if p else b)
        powers.append(row)
    s=[0]*n; last=0; ret=0
    for j in range(1,1<<n):
        gray=j^(j>>1)
        i=(gray^last).bit_length()-1
        c=1 if gray&(1<<i) else -1
        for h,r in enumerate(powers): s[h]+=c*r[i]
        term=prod(s)
        ret+=term if (n-gray.bit_count())%2==0 else -term
        last=gray
    return ret%p if p else ret


def parts_of(n):
    out=set()
    @lru_cache(None)
    def go(N,up):
        if N==0: return {()}
        return {(i,)+a for i in range(2,min(N,up)+1) for a in go(N-i,i)}
    return {tuple(sorted(w)) for w in go(n,n) if len(w)>1}


def check_layouts():
    # Both lists are data, not executable source. Verify them independently.
    files=(SOURCE/'REPLAY.txt',SOURCE/'ROUND2_WIDTHS_REPLAY.txt')
    valid={}
    done=set()
    for f in files:
        for line in f.read_text().splitlines():
            if not line.startswith('layout '): continue
            a,ns,l=line.split(' ',2)
            n=int(ns)
            if n>11: continue
            i=l.index(') ')
            P,W=literal_eval(l[:i+1]),literal_eval(l[i+2:])
            assert sorted(sum(W,()))==list(range(1,n+1)) and tuple(map(len,W))==P
            done.add((n,tuple(sorted(P))))
            for S in W:
                if (n,S) in valid: continue
                valid[n,S]=True
                if len(S)==2:
                    assert all(sum(S)%p for p in primes_to(2*n) if p>n+1)
                else:
                    assert max(Counter(Q(y,x) for x,y in combinations(S,2)).values())<=2
                    for p in primes_to(n*n):
                        if p>n+1:
                            assert any(Ryser(S,t,p) for t in range(1,p-1) if gcd(t,p-1)==1)
    assert done=={(n,t) for n in range(1,12) for t in parts_of(n)}
    return len(done),len(valid)


def per_exceptions():
    cases={3:{},4:{7:None,11:3},5:{7:None,17:3},6:{41:3,43:5},
           7:{},8:{11:3,17:3,61:7},9:{13:None},10:{13:None},11:{13:None}}
    tot=0
    for k,d in cases.items():
        cap=k*k if k<6 else k**3-1
        W=tuple(range(1,k+1))
        allps=[p for p in primes_to(cap) if p>k+1]
        got={p for p in allps if Ryser(W,1,p)==0}
        assert got==set(d)
        for p,t in d.items():
            if t is not None:
                assert gcd(t,p-1)==1 and Ryser(W,t,p)
            else:
                assert all(find_rainbow(W,X,p,add=False) for X in combinations(range(1,p),k))
        tot+=len(allps)
    diag={9:(2**12*3**6*7*13,[(21067,5,8897),(310959731,3,97210333),(19731597367,5,5362920097)]),
          10:(2**15*3**9*5*11**2*13,[(1663,5,164),(1820223851,3,1245816436),(6992566462755073,5,182977016306947)])}
    for k,(small,factors) in diag.items():
        W=tuple(range(1,k+1))
        assert Ryser(W)==small*prod(p for p,t,a in factors)
        for p,t,a in factors:
            assert gcd(t,p-1)==1 and Ryser(W,t,p)==a
        assert all(Ryser(W,t,13)==0 for t in (1,5,7,11))
    return tot


def verify_caps():
    for k in range(5,12):
        bound=Q(k*(k-1))+Q(2*k*(k-2),3*k-10)
        for h in range(k+1):
            lhs=comb(h,2)-Q(2,k-2)*comb(h,3)+Q(3,(k-2)*(k-3))*comb(h,4)
            assert lhs<=comb(h,2)-Q(2,3*(k-2))*(2*comb(h,2)-h)
        if k<6: continue
        def fan(x):
            return comb(k-x,2)+3*(k-x)+x
        E=fan(4) if k<10 else (34 if k==10 else 44)
        if k<9:
            b=k//3
            over=max((k//2-b)*D-sum((b-k//2**s)*max(0,s*D-(s-1)*k)
                                     for s in range(2,k.bit_length())) for D in range(k+1))
            assert b*E+over<bound
        else:
            over=max((k//2-2)*D+b+c-max(0,3*D-2*k)-max(0,2*b-k)-max(0,2*c-k)
                         -(max(0,D+b-k) if k>=10 else 0)
                     for D,b,c in product(range(k+1),repeat=3))
            assert 2*E+over<bound
            if k==11:
                assert over==30 and bound==Q(2728,23)
    n=11; pss=[p for p in primes_to(isqrt(n**3-1)) if p>n+1]
    assert pss==[13,17,19,23,29,31]
    out=[]
    for p in pss:
        # Count orbits by averaging fixed exponent multiplicity vectors over
        # the p-1 rotations of the GROUP, rather than cyclic gap words.
        q=p-1; count=0
        for r in range(q):
            g=gcd(r,q); l=q//g
            if n%l==0:
                count+=comb(n//l+g-1,g-1)
        assert count%q==0
        out.append(count//q)
    assert out==[58786,482885,1193010,5864750,42975796,77060048]
    return out


def prime_power_escapes():
    # Arithmetic only: no search over mixed boards or over large primes.
    ans=[]
    for k,stop in ((12,127),(13,163)):
        W=tuple(range(1,k+1))
        M=Ryser(W)
        for p in primes_to(k+1):
            while M%p==0: M//=p
        T=[p for p in primes_to(stop) if p>=3]
        assert M>1 and prod(T)>M
        assert all(Ryser(W,1,p) for p in T if p>k+1)
        assert all(gcd(M,Ryser(W,t,M))==1 for t in T)
        ans.append(len(T))
    return ans


def audit_6():
    orbits=verify_caps()
    total=per_exceptions()
    n,b=check_layouts()
    print(f'[6b] n=12/13 prime-power escape lists (arithmetic only): {prime_power_escapes()}')
    print(f'[6] {n} layouts, {b} distinct blocks, {total} prime-permanent tests, n=11 independent orbit census {orbits}; see C++ follow-up replay')

if __name__ == "__main__":
    p=argparse.ArgumentParser()
    p.add_argument('sections',nargs='*',type=int)
    for i in p.parse_args().sections or [1,2,3,4,5,6]:
        globals()[f'audit_{i}']()
