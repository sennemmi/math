#!/usr/bin/env python3
"""All changed numerical endpoints for ROUND7_THRESHOLD_397.md, using rationals."""
from fractions import Fraction as F
from math import factorial


def log_unit(z, n=30):
    assert 1 <= z <= 2
    w = (z-1)/(z+1)
    s = sum(2*w**(2*j+1)/F(2*j+1) for j in range(n))
    return s, s + 2*w**(2*n+1)/(F(2*n+1)*(1-w*w))


def lg(z):
    z, k = F(z), 0
    assert z >= 1
    while z > 2:
        z /= 2
        k += 1
    a,b=log_unit(z)
    c,d=log_unit(F(2))
    return a+k*c,b+k*d


def below(z,w):
    return z<1 or lg(z)[1] < w


def Q(s):
    return F(s)


C,W,L,S=397,F(271),Q("275.16"),332_400
D,G,X,T,V,Z=map(Q,("0.076829","0.1795764","0.011608","0.302182","0.3551","0.0684282"))
l2,h2=lg(2)
lo,hi=lg(L)
mu=G/2-D
la=G-F(1,8)
lp=la+T*D/4
p3=(1-T)*D
short=(1-6*D)/16
A=1-6*G-(1-T)*D+4*Z-4*V*lp
B=F(1,2)-2*G-D/2-p3/2
Cf=F(1,2)-2*G
E=F(1,4)-G-(3+T)*D/4+V*lp
a=min(A/6,B/6,Cf/4,E/3,short)

assert C*l2-lg(F(101,100))[1]>L and (C-6)*l2>W and C*l2-F(1,255)>L
assert (F(1,2)-D)*C*l2>lg(101)[1]
assert 0<D<G and 0<mu and G>=F(1,8)
assert G*L>6*hi and (1-G)*L>6*hi
assert Q(".19")*L>6*hi and D+G<F(1,2)-Q(".19") and 2*G<1-Q(".19")
assert D*L/2>4*h2+hi/2 and D*L>F(3,2)
assert D*L>lg(S)[1]+F(3,2)*hi

# High-defect entropy: small and large count split at m/(2L).
assert lg(F(202,100))[1] < Q(".71")
assert F(7,2)*(Q("1.71")+5*hi) < Q(".38")*L
assert Q(".38")/2+Q(".00001")<F(2,5)*l2
assert (1-Q(".000000001"))*(L-1)>Q(".996")*L
assert Q(".38")/Q(".996")+Q(".00003")<F(2,5)
assert l2/10>F(1,32)
assert below(2*10**9*L**5,L)
assert below(300000*L**4,(F(1,2)-D)*L)
assert 32*L**4*(L+lg(100)[1]) < L**8/factorial(8)

# Intermediate defect, with .495 times eta and eta/260.
assert F(3,4)*(1-L**-4)>F(36,49)
assert 4*F(101,100)*F(13,3)==F(1313,75) and F(7)<2*F(13,3)
assert below(F(1313,75)/Q(".495"),mu*L)
assert 4*hi/(3*L)<F(1,4) and 10/L**5+8/L**2<lo/(F(375,2)*L)
assert lo>Q("5.61")
assert F(4,3)*lo*(F(1,2)-Q(".495")-F(1,250))>F(1,160)
assert 32/L**5+6/L**2+h2+Q(".99")/4<1
assert (L+h2)/(3*L)<Q(".34") and 8/L**6<F(1,2000)
assert L**5/160>L+lg(400)[1] and L**6>L+lg(200)[1]

# Actual logarithmic loss, §6 positive budgets, and the three residual tails.
assert L>265 and lg(32)[1]<F(7,2)
assert Q("1.424")**2>2*(1+F(7,2)/265) and Q("1.4")**2<2
assert F(50,49)*Q("1.424")+3/(Q("1.4")*265)<Q("1.47")
assert Q(".707")**2<F(1,2) and Q(".922")**2<(1+Q(".707"))/2 and Q(".98")**2<(1+Q(".922"))/2
assert 2*X*L>2*lg(Q("1.47"))[1]+hi
assert 0<X<T*D/2 and 0<p3<G and D/2<=2*la<=G
assert 0<T<1 and 0<V<1 and 0<Z<G
assert Z<=la+(2-5*T)*D/12+V*lp/2
assert 3*Z/2<=F(1,8)+(1-2*T)*D/4+V*lp
assert Z/4<=(1+V)*lp/2
assert all(y>0 for y in (A,B,Cf,E,short,a))
assert 0<X<short
u=F(22,25)
v=u/2
rho=Q(".931")
count_log=3*(lg(1/v)[1]+v+v*v+F(2,3)*v**3)
assert count_log+lg(1/rho)[1]<2+a*L
assert short*L>lg(10600)[1]
assert (F(1,4)-F(3,2)*D-X)*L>lg(10000)[1]
short_sum=4*sum(F((j+1)**3*factorial(j)**2,10600**j) for j in range(2,250))
assert short_sum<F(1,10000)
assert sum(F(2)**j/factorial(j) for j in range(16)) + F(2)**16/factorial(16)*F(17,15) < F(15,2)
long_sum=30*rho**250*(250-249*rho)/(1-rho)**2
assert F(4,10000)+short_sum+long_sum<Q(".044")

# Uniform normal board and thin group board. The latter uses L=ln(q)
# only, since its vertex count and absorbed failure factor are special.
# The retained tri-partition reduces the sum of squared flip bounds.
assert (4*Q("1.02")**2+4*Q("1.02")*Q(".02"))/Q(".999998")**2 < F(17,4)
assert F(2)/Q(".999998")<4 and below(10**6,W/2)
assert below(27*W,(F(72,17)-4)*W)
assert Q("1.02")*(F(302,W)+6)+F(9,W)<32
assert F(6,301)<F(1,50) and F(301*4096,4095)<302
err=F(1269,250)
assert err/254<F(1,50) and F(254*4096,4095)<255
assert 3*(2+F(1,16))*(2+F(256,255))<19
exp_thin=2*err**2/17
assert err*254/8>exp_thin
assert below(19*L,(exp_thin-3)*L)
assert Q("1.02")*(F(255,L)+err)+F(9,L)<Q("6.157")
assert F(255,256)*F(S,30*1792)>Q("6.157")
assert F(S**2,2**38)*L**3>3*L+lg(800)[1]
g=eta=F(1,256)
al=2*eta
assert g**5+10*g*g<g/2 and 24*g<F(1,10)
assert (1-al)**2*(F(254,255)-F(1,10000))>F(98,100)
assert al*(4+F(1,1000))+F(1,1000)<F(33,1000)
assert (1-al)**2*(1-3*g/7)-F(37,1000)*g/(1-g)>F(98,100)
assert (1-al)**2/14>F(7,100)
assert F(102,100)**2*F(98,100)>1
assert F(6*301,8)>F(72,17) and W/2>12*h2
assert 8/F(49,100)**2<100 and S**2*L>100000 and S**2*L**2>320000000 and S>40000
assert (F(98,100)*(F(1,20)-F(1,400))-F(9,10)*F(1,20))/32>F(1,2**15)
assert (F(11,10)*F(1,20)-F(101,100)*(F(1,20)+F(1,400)))/32>F(1,2**15)
U,P,LLL=Q("2.7"),Q("5.45"),30
assert (4+eta)*F(11,10)/F(81,100)<P
assert U*P*(256*7)*F(256,255)<S
assert 2*U*P/LLL/(1-F(1,256))<lg(U)[0]

# The older mirror/linear assembly only needs these inequalities.
k0, pool, B0=2**96,2**70,16000
assert 2**C>4096*k0**4+1 and pool>4096*B0**4+1
assert (2*pool)**2<2**C
assert F(137,k0)+F(1,2**50)+F(2*pool,k0)<Q(".001")
assert F(1,1000)+F(1,113)+F(1,64)<Q(".026")
assert Q(".026")*F(B0,B0-1)<Q(".162")**2
y=Q("3.4")
assert (1+y/(B0*(B0-1)))*(1+y*Q(".026"))**2*(1+y*Q(".162"))**2<y
assert below(2**32*1024*(W+6)**2,W)
assert below(2**80*6000*W,W)
assert below(2**72*5120*(2*W)**2,W/2)
assert below(2**23*W/F(98,100),W)
print(f"K=N₁=2^{C}; δ={D}; spectral margin a={a}; seam={S}; rho<={rho}; all exact rational checks passed.")
