"""Exact checks for the free-palette estimate above exponent 2/3.

Python 3.10+ and the standard library suffice. All endpoint comparisons
use rational arithmetic. The finite component test supplements the
general connectivity argument given in the paper.
"""
from fractions import Fraction as Q
from math import factorial

if not __debug__:
    raise RuntimeError("Enable assertions to run the certificate.")

EPS = Q(4, 75)
GAMMA = Q(".441")
POWER = Q(2, 3) + EPS
SAVE = Q(".0017")
L = Q(34000)
ERROR = Q(1, 10**12)


def lower(x):
    """Positive Taylor polynomial for exp(x)."""
    assert x >= 0
    return sum(Q(x)**j/factorial(j) for j in range(49))


def upper(x):
    assert 0 <= x < 50
    return lower(x) + Q(x)**49/factorial(49)/(1-Q(x)/50)


def connected():
    # Local identity for the contribution of one incidence component.
    for ell in range(2, 65):
        for a in range(ell//2+1):
            for b in range(ell-2*a+1):
                if a+b == 0:
                    continue
                raw6 = -3*ell + 3*a + 2*b + (2 if b else 3)
                slack = 2*(ell-2*a-b) + a - int(b == 0)
                assert slack >= 0 and raw6 + slack == -ell+2
    # g = g1+g2, c = g3, n = total nodes, bad = nodes with bad blocks.
    # Verify the global affine identities on coordinate vectors.
    for i in range(6):
        r, g, c, b, n, bad = [Q(i == j) for j in range(6)]
        raw6 = -6*r + 3*g + 2*b + 3*n - bad
        P = 2*r - g - c - b
        assert raw6 + 2*P == -(P+b) + 3*(n-c) - bad
        d = b-bad
        assert b-d/2 == (b+bad)/2
    # For r >= 4, n <= r/2+1 implies 2r-2n >= r-2 >= r/2.
    # For r = 3 we use n <= 2.
    assert 2*3 - 2*2 >= Q(3, 2)
    assert 1 - Q(2, 4) >= Q(1, 2)
    assert (2+Q(1, 2)+Q(1, 3))/2 == Q(17, 12)
    assert Q(1, 12) - EPS*Q(17, 12) == Q(7, 900)
    # For r >= 17, the integer P+b >= r/2 is at least 9.
    assert (17+1)//2 == 9
    assert (1-Q(3, 9))/6 == Q(1, 9)
    increment = GAMMA-Q(1, 3)
    assert 0 < EPS <= increment
    assert (Q(1, 9)-increment)/2 == Q(31, 18000) > SAVE
    assert Q(7, 900) > SAVE
    print("Incidence identities, connected component bounds and both signs of P passed")


def residual():
    ratio = Q(".00003")
    assert lower(Q(7, 2)+L*SAVE)*ratio > 4*256
    assert upper(2) < 8
    # Sum 8*r*ratio**r from r=17, and also check the coarser tail from 3.
    for j in (3, 17):
        assert 8*ratio**j*(j-(j-1)*ratio)/(1-ratio)**2 < Q(1, 10**11)
    assert 3*Q(7, 900) == Q(7, 300)
    assert 14*factorial(17)**2*10**30 < 2**(50000*7//300)
    print("Residual coefficient bound on |z| <= 4 and atoms of sizes 3 to 16 passed")


def arc_errors():
    assert upper(Q(".69")) < 2 < lower(Q(".694"))
    assert 50000*Q(".69") - Q(".01") > L
    assert POWER == Q(".72") and GAMMA == Q(".441")
    assert 3*EPS == Q(".16") and 3*EPS*(L+Q(".01")) < Q(".161")*L
    assert 50000*3*EPS == 8000
    # M >= exp(L/3)/2 >= L^6 and 100 M <= sqrt(N).
    assert lower(L/3) > 2*L**6
    assert lower((Q(".5")-GAMMA)*L) > 100
    assert lower((1-GAMMA)*L) > 2*L**4
    assert lower(Q(".28")*L) > Q("1.01")*L**4
    assert upper(Q("10.4")) < L and 4*Q("10.4") - Q(".694") > 40
    # Regular and exceptional estimates at m = k^gamma.
    gap = GAMMA/2 - Q(1, 6) - EPS
    assert gap == Q(".0005")
    eta = Q(2, 5)*(1-GAMMA)
    assert eta == Q(".2236") < Q(".25")
    assert lower(gap*L) > 16 and upper(Q(".22"))*(1-eta) < 1
    assert Q("1.01")**2/16 < Q(".45")*Q(".22")
    assert 11/L**5 + 12/L**2 < 8*Q("10.4")/(5*200*L)
    # For q=1 the hole term costs .45 b, with b = -log(1-eta).
    # At the endpoint that allowance would exceed eta/2.
    assert Q(".45")*(eta+eta**2/2+eta**3/3) > eta/2
    trivial = Q(1, 2) - Q(".45") - Q(1, 200)
    assert trivial == Q(".045")
    # For q != 1 pay for all t terms with the binomial ratio first.
    assert -20 + 4 + 6 == -10
    assert Q("1.01") < 6 and 2*2*Q("1.01") < 6
    nontrivial = Q(1, 2) - Q(1, 200)
    assert nontrivial == Q(".495")
    assert min(trivial, nontrivial) > Q(".01")
    print("Separate middle-range losses for trivial and nontrivial backgrounds passed")
    assert Q(2, 5)*(1+Q(".01")/L) < Q(".41")
    assert 34/L**5 + 8/L**2 + Q(".694") + 6*Q("1.01")/16 < 2
    assert Q(".09")*4*Q("10.4") > 3
    # Nontrivial low background, t >= 100M, v <= 2t.
    assert (Q(".73")-POWER)*L > Q(".694")
    assert lower(L/2) > 10000 and Q(10, 10000)+4/L < Q(".005")
    assert Q(2, 10000)+Q(".02") < Q(".13") - Q(".1")
    # Compare each exponent with (15 exp(.161 L)+3L). Divide first
    # by exp(.161 L), using L <= exp(.161 L). The resulting lower
    # bounds are increasing for L >= 34000.
    a = Q(".161")
    assert lower(a*L) > L and a*L > 1
    assert lower((Q(1, 3)-a)*L) > 18*200*L
    assert L*lower((Q(1, 2)-a)*L) > 18*10
    assert lower((1-a)*L) > 18*32*L**4
    assert (Q(1, 3)-a)*L > 1 and (1-a)*L > 4
    assert 3*Q("1.01") < lower(L)
    print("Other arcs and comparison with exp(-10 Lambda) passed")


def gamma_bounds():
    # rho=N^(-1/5). Both original and tilted shapes are within
    # rho*N/2 of N, so a failure requires a deviation >= rho*N/2.
    assert lower((Q(".8")-Q(".72"))*L) > 6
    assert lower(Q(".2")*L) > 100
    assert Q(1, 20)-Q("1.01")/100 > Q(1, 40)
    assert lower((Q(".6")-3*EPS)*L) > 40*100
    # Typical z. Convexity gives (1+rho)^(-4) >= 1-4*rho, and
    # (1-rho)^4 >= 1-4*rho.
    rho = Q(".01")
    assert (1-rho)**2 > Q(".5") and 4/(1-4*rho) < 8
    assert lower((Q(".2")-3*EPS)*L) > 10**20
    assert Q(8, 10**20) + Q(2**16, 10**30) < Q(1, 10**14)
    assert upper(ERROR)-1 < 2*ERROR
    central = 2*ERROR + (1+2*ERROR)*Q(1, 10**11)
    assert central < Q(2, 10**11)
    # Absolute coefficient majorants at 2z and exp(theta).
    assert 16 + Q(4**16, 10**30) < 17
    assert Q(".69")*lower((Q(1, 3)-Q(".161"))*L) > 200
    theta = Q(1, 10**6)
    assert theta*lower(Q(".28")*L) > 8
    assert upper(2*theta)+upper(16*theta)/10**30 < 2
    # Lambda >= 10, M log 2 > 100 Lambda, N^.6/40 > 100 Lambda.
    # The four errors are the Taylor truncation after multiplication
    # by exp(-h2), omitted probability, tilted tail and the other arcs.
    assert 2 < ERROR*lower((100-17-1)*10)
    assert 4 < ERROR*lower(100*10)
    assert 8 < ERROR*lower((100-2-1)*10)
    assert 3 < ERROR*lower((10-1)*10)
    assert central + 3*ERROR < Q(1, 10**8)
    assert Q(1, 10**8) + Q(1, 10**10) < Q(".000001")
    print("Central Gamma comparison, tilted tails and relative error passed")


def count_corollaries():
    factor = 1-Q(".000001")
    assert factor > Q(".5")
    assert factor > Q(".36")*upper(1)  # t <= N^(2/3) gives h2 >= -1
    assert factor > Q(".5")*upper(Q(".5")+Q(1, 2*4096**3))
    print("Counting corollaries passed")


if __name__ == "__main__":
    connected()
    residual()
    arc_errors()
    gamma_bounds()
    count_corollaries()
