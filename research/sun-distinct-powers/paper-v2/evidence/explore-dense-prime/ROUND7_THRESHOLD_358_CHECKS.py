#!/usr/bin/env python3
"""All changed numerical endpoints for ROUND7_THRESHOLD_358.md, using rationals."""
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


C,W,L,S=358,F(243),Q("248.13"),47_900
D,G,X,T,V,Z=map(Q,("0.0767659","0.1762564","0.0126641","0.329945","0.3704678","0.0641644"))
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
assert F(7,2)*(Q("1.71")+5*hi) < Q(".42")*L
assert Q(".42")/2+Q(".00001")<F(9,20)*l2
assert (1-Q(".000000001"))*(L-1)>Q(".995")*L
assert Q(".42")/Q(".995")+Q(".00003")<F(9,20)
assert l2/20>F(1,32)
assert below(2*10**9*L**5,L)
assert below(300000*L**4,(F(1,2)-D)*L)
assert 32*L**4*(L+lg(100)[1]) < L**8/factorial(8)

# Intermediate defect, using m/k <= L^-4 and exact normalized coefficients.
assert Q(".6")*(1-L**-4)>F(100,169) and (1-L**-4)*Q("1.01")**2>1
assert Q(".1")<=G and G<=Q(".2")
assert Q("3.61")*Q("1.01")*F(9,4)/F(4,5)==F(328149,32000)
assert Q("6.06")<2*Q("3.61")
assert F(12,5)*lo>1
assert below(Q("3.61")*Q("1.01")/(lg(F(45,29))[0]*Q(".495")),mu*L)
assert 11/L**5+8/L**2< F(16,9)*lo/(300*L)
assert F(16,9)*lo*(F(1,2)-Q(".495")-F(1,300))>F(1,160)
assert F(4,9)*(1+lg(F(101,100))[1]/L)<Q(".445")
assert 4*lo*(F(1,2)-Q(".445"))-(33/L**5+6/L**2+h2+(Q("6.06")/Q("3.61"))*Q(".495")*lg(F(5,3))[1])>F(1,12)
assert 8/L**6<F(1,2000)
assert L**5/160>L+lg(400)[1] and L**6/12>L+lg(200)[1]

# Actual logarithmic loss, §6 positive budgets, and the three residual tails.
assert L>240 and lg(32)[1]<F(7,2)
assert Q("1.425")**2>2*(1+F(7,2)/240) and Q("1.4")**2<2
assert F(50,49)*Q("1.425")+3/(Q("1.4")*240)<Q("1.47")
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
rho=Q(".96")
count_log=3*(lg(1/v)[1]+v+v*v+F(2,3)*v**3)
assert count_log+lg(1/rho)[1]<2+a*L
assert short*L>lg(4200)[1]
assert (F(1,4)-F(3,2)*D-X)*L>lg(10000)[1]
short_sum=4*sum(F((j+1)**3*factorial(j)**2,4200**j) for j in range(2,8))
assert short_sum<F(1,10000)
assert sum(F(2)**j/factorial(j) for j in range(16)) + F(2)**16/factorial(16)*F(17,15) < F(15,2)
Gm, Vm, Zm=Q(".15"),Q(".6809208"),Q(".037908")
lm=Gm-F(1,8); lpm=lm+T*D/4
assert 0<p3<Gm and D/2<=2*lm<=Gm
assert Zm<=lm+(2-5*T)*D/12+Vm*lpm/2
assert 3*Zm/2<=F(1,8)+(1-2*T)*D/4+Vm*lpm
assert Zm/4<=(1+Vm)*lpm/2
am=min((1-6*Gm-p3+4*Zm-4*Vm*lpm)/6,(F(1,2)-2*Gm-D/2-p3/2)/6,
       (F(1,2)-2*Gm)/4,(F(1,4)-Gm-(3+T)*D/4+Vm*lpm)/3,short)
assert count_log+lg(F(100,11))[1]<2+am*L
assert Gm*L>10*h2  # above n^.15 the first possible integer is >1024
mid_sum=30*F(11,100)**8*(8-7*F(11,100))/(1-F(11,100))**2
long_sum=30*rho**1024*(1024-1023*rho)/(1-rho)**2
assert F(4,10000)+short_sum+mid_sum+long_sum<F(1,1000)

# Uniform normal board and thin group board. The latter uses L=ln(q)
# only, since its vertex count and absorbed failure factor are special.
# The retained tri-partition reduces the sum of squared flip bounds.
assert (4*Q("1.02")**2+4*Q("1.02")*Q(".02"))/Q(".999998")**2 < F(17,4)
assert F(2)/Q(".999998")<4 and below(10**6,W/2)
assert below(27*W,(F(72,17)-4)*W)
assert Q("1.02")*(F(302,W)+6)+F(9,W)<32
assert F(6,301)<F(1,50) and F(301*4096,4095)<302
err=F(136,25)
assert (4*Q("1.07")**2+4*Q("1.07")*Q(".07"))/Q(".999998")**2 < Q("4.88")
assert err/78<Q(".07") and F(78*4096,4095)<79
assert 3*(2+F(1,16))*(2+F(256,255))<19
exp_thin=err**2/Q("9.76")
assert err*78/8>exp_thin
assert below(F(19,2)*L,(exp_thin-3)*L)
assert Q(".92")*Q("1.043")**2>1
assert F(2)/F(999998,1000000)<3
assert Q("1.043")*(F(79,L)+err/2)+F(16,L)<Q("3.234")
assert F(255,256)*F(S,14715)>Q("3.234")
assert F(S**2,2**40)*L**3>3*L+lg(800)[1]
assert F(255,256)*F(1,50)**2*F(10,109)**2>F(1,2**19)
g=F(1,256)
eta, al, beta_c = F(1,50),F(1,25),F(10,109)
assert g**5+10*g*g<g/2 and 24*g<F(1,10)
assert below(400000,W) and (1-al)**2*(F(254,255)-F(1,100000))>Q(".9179")
assert al*3+Q(".0001")+Q(".005")==Q(".1251")
assert al*2+Q(".0001")+Q(".001")==Q(".0811")
assert (1-al)**2*(F(1,2)-3*beta_c)>Q(".1251")+Q(".0811")
assert (1-al)**2*(1-3*beta_c*g)-Q(".1251")*g/(1-g)>Q(".92")
assert al+g/1000<F(1,20) and al/F(1000)<Q(".0001") and S>1000
assert F(6*301,8)>F(72,17) and W/2>12*h2
assert 8/F(49,100)**2<100 and S**2*L>100000 and S**2*L**2>320000000 and S>40000
x=F(1,200); lower=Q(".9075"); upper=Q("1.01")
assert (Q(".9179")*(x-x*x)-lower*x)/32>F(1,2**21)
assert (upper*x-(x+x*x))/32>F(1,2**21)
U,P,LLL=Q("2.7"),Q("4.94"),27
assert (4+eta)*upper/lower**2<P
assert F(255,256)*eta*beta_c*S*L>256*U*P
assert 2*U*P/LLL/(1-F(1,256))<lg(U)[0]

# The older mirror/linear assembly only needs these inequalities.
k0, pool, B0=2**85,2**70,16000
assert 2**C>4096*k0**4+1 and pool>4096*B0**4+1
assert (2*pool)**2<2**C
assert F(137,k0)+F(1,2**44)+F(2*pool,k0)<Q(".001")
assert F(1,1000)+F(1,113)+F(1,64)<Q(".026")
assert Q(".026")*F(B0,B0-1)<Q(".162")**2
y=Q("3.4")
assert (1+y/(B0*(B0-1)))*(1+y*Q(".026"))**2*(1+y*Q(".162"))**2<y
assert below(2**32*1024*(W+6)**2,W)
assert below(2**80*6000*W,W)
assert below(2**72*5120*(2*W)**2,W/2)
assert below(2**23*W/F(98,100),W)
print(f"K=N₁=2^{C}; δ={D}; spectral margin a={a}; seam={S}; rho<={rho}; all exact rational checks passed.")
