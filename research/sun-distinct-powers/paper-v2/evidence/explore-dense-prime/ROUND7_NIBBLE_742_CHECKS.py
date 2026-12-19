#!/usr/bin/env python3
"""Exact rational endpoint checks for ROUND7_NIBBLE_742.md."""
from fractions import Fraction as F
from math import factorial


def log1to2(z, terms=30):
    assert 1 <= z <= 2
    x = (z-1)/(z+1)
    a = sum(2*x**(2*j+1)/F(2*j+1) for j in range(terms))
    return a, a + 2*x**(2*terms+1)/(F(2*terms+1)*(1-x*x))


def logarithm(z):
    z = F(z)
    assert z >= 1
    n = 0
    while z > 2:
        z /= 2
        n += 1
    a, b = log1to2(z)
    lo, hi = log1to2(F(2))
    return a+n*lo, b+n*hi


def below_exp(a, x):
    return a < 1 or logarithm(a)[1] < x


lo2, hi2 = logarithm(2)


def fourier(C, L0, delta, gamma, seam):
    L = F(L0)
    lo, hi = logarithm(L)
    mu = gamma/2-delta
    amin = min((1-8*gamma)/16,(1-12*delta)/16)
    assert 0 < delta < gamma and 0 < mu
    assert 8*gamma < 1 and 12*delta < 1 and amin > 0
    assert C*lo2 - logarithm(F(101,100))[1] > L
    assert (F(1,2)-delta)*C*lo2 > logarithm(101)[1]
    assert gamma*L > 6*hi and (1-gamma)*L > 6*hi
    assert 3*L/10 > 6*hi and gamma+delta < F(1,5) and 2*gamma < F(7,10)
    assert delta*L/2 > 4*hi2+hi/2 and delta*L > F(3,2)
    assert delta*L > logarithm(seam)[1]+F(3,2)*hi
    v = 3+5*hi
    assert 4*v/(3*L) < F(3,25) and 4*v < F(27,100)*L
    assert below_exp(60*L**5,L)
    assert F(19,20)*(L-1) > F(9,10)*L
    assert F(3,10)+F(15,1000) < F(3,8)
    assert below_exp(600*L**4,(F(1,2)-delta)*L)
    assert 32*L**4*(L+logarithm(100)[1]) < L**8/factorial(8)
    assert below_exp(F(606,25)/F(497,1000),mu*L)
    assert 4*hi/(3*L)<F(1,4) and 10/L**5+8/L**2 < lo/(300*L)
    assert lo > 6
    assert 32/L**5+6/L**2+hi2+F(497,2000) < 1
    assert (L+hi2)/(3*L) < F(34,100)
    assert 8/L**6 < F(1,2000)
    assert amin*L > logarithm(53)[1]+F(183,1000)
    assert logarithm(F(6,5))[1] < F(183,1000)
    assert (1-12*delta)*L/16 > logarithm(12)[1]+16*hi2
    assert (1-12*delta)*L/16 > logarithm(12)[1]+2*logarithm(7)[1]+11*hi2
    assert F(4,2**11-1)+4*F(1,2**4)**8/(1-F(1,2**4)) < F(2,1000)
    assert 20*F(5,6)**63 < F(9,1000)
    assert L**5/250 > L+logarithm(400)[1] and L**6 > L+logarithm(200)[1]
    assert logarithm(53)[0] > 3*hi2+F(15,8)
    print(f"Fourier: C={C}; L0={L}; delta={delta}; gamma={gamma}; a={amin}; seam={seam}.")



fourier(742,F(2057,4),F(46856,10**6),F(108839,10**6),2490000)

g = eta = F(1,256)
alpha = 2*eta
W,L = F(510),F(2057,4)
S=2490000
k0,Tmax,B = 2**180,2**70,16000
assert 2**742 > 4096*k0**4+1
assert Tmax > 4096*B**4+1
assert 2*Tmax < 2**371
assert (742-6)*lo2 > W and 742*lo2-F(1,255) > L
assert F(137,k0)+F(1,2**92)+F(2*Tmax,k0) < F(1,1000)
assert F(1,1000)+F(1,113)+F(1,64) < F(26,1000)
assert F(26,1000)*F(B,B-1) < F(162,1000)**2
y = F(17,5)
assert (1+y/(B*(B-1)))*(1+y*F(26,1000))**2*(1+y*F(162,1000))**2 < y

assert g**5+10*g*g < g/2 and 24*g < F(1,10)
assert below_exp(2**32*1024*(W+6)**2,W)
assert below_exp(2**80*6000*W,W)
assert below_exp(2**72*5120*(2*W)**2,W/2)
assert below_exp(2**23*W/F(98,100),W)
assert 54 < 55 and below_exp(54,F(2,5)*W)
assert F(102,100)**2 * F(98,100) > 1
assert F(27,1351)<F(1,50) and F(1351*4096,4095)<1352
assert F(27**2,160)-4==F(89,160)
assert below_exp(54,F(9,160)*W)
assert 27*1351>8*F(27**2,160) and W/2>12*hi2
assert F(102,100)*(F(1352,W)+27)+F(9,W)<F(3027,100)

assert (1-alpha)**2*(F(254,255)-F(1,10000)) > F(98,100)
assert alpha*(4+F(1,1000))+F(1,1000) < F(33,1000)
assert (1-alpha)**2*(1-3*g/8)-F(37,1000)*g/(1-g) > F(98,100)
assert (1-alpha)**2/8 > F(7,100)
assert 8/F(49,100)**2 < 100 and S**2*L > 100000
assert S**2*L**2 > 320_000_000 and S > 40_000
assert (F(98,100)*(F(1,20)-F(1,400))-F(9,10)*F(1,20))/32 > F(1,2**15)
assert (F(11,10)*F(1,20)-F(101,100)*(F(1,20)+F(1,400)))/32 > F(1,2**15)
assert F(S**2,2**38)*L**3 > 3*L+logarithm(800)[1]
assert 5*F(11,10)/F(81,100) < 7
assert F(35*2048,2*S)*F(256,255) < F(1,64)
assert F(7,8)/F(63,64) == F(56,63) < logarithm(F(5,2))[0]
assert F(255,256)*F(S,40*2048) > F(3027,100)
print("Dense seam and global certificate: K=N1=2^742, g=1/256, seam=2490000.")
