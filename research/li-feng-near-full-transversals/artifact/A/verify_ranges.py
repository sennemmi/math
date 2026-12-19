"""Exact arithmetic checks for the two prescribed-palette ranges (Python 3.10+)."""
from fractions import Fraction as Q
from math import factorial as fact

if not __debug__:
    raise RuntimeError("Enable assertions when running the certificate.")


def lower(x, j=60):
    """Lower bound for exp(x) for nonnegative rational x."""
    assert x >= 0
    return sum(x**i / fact(i) for i in range(j + 1))


def upper(x, j=60):
    """Bound the omitted positive series by a geometric series."""
    assert 0 <= x < j + 2
    return lower(x, j) + x**(j + 1) / fact(j + 1) / (1 - x / (j + 2))


# Compare both thresholds at the second exponent of Li, Theorem B.
delta_star = Q(6, 59) + Q(1, 500000)
assert Q(".1") <= delta_star < Q(1, 8)
start = 40 / (Q(1, 8) - delta_star)
assert start == Q(1180000000, 687441) and 1716 < start < 1717
print("Earlier second exponent: 2^1717 suffices in Theorem 1.1(ii)")

# Common size estimates and the middle range.
n0, L0 = Q("248.14"), Q("248.13")
assert upper(n0 / 358) < 2 < lower(Q(".694"))
assert 358 * Q(".375") > 10 and Q(1024, 1023) <= Q("1.01")
assert upper(Q("5.5")) < L0 and L0**4 > 10**6
assert lower(Q(".176") * L0) > 4096 * L0**3 > 32
assert lower(Q(".75") * L0) > L0**4
assert Q(".176") * L0 > 3 and Q(".75") * L0 > 4
assert 4096 * L0 > 10 and 4096 * L0**2 > 100

for n, xi in ((n0, Q(".0126641")), (Q(1100), Q(".004"))):
    assert 2 * xi * n > 1 and lower(2 * xi * n) > Q("1.47")**2 * n


def check_regular(L, h, eta, loss):
    assert 5 / L + 22 * (Q("3.61") * h - eta / 2) < -loss


a, c = Q(".577"), Q(".465")
for y, cap, slope in ((Q(".824"), Q(".066"), Q(".081")),
                      (Q(".82"), Q(".04"), Q(".049"))):
    assert lower((1 - a - y / 2) * L0 - Q(".01") * a) * cap > 1
    assert cap < y * slope
assert c * Q(".824") < Q(".4") and c * (1 + Q(".01") / L0) < Q(".4651")
check_regular(L0, Q(".049"), c, Q(".2"))
assert (1 - c * Q(".82")) * upper(Q(".48")) < 1
assert 5 / L0**2 + Q("3.61") * Q(".066") - Q(".24") < -Q(".2") / L0
assert Q("6.06") * Q(".081") / L0 < Q(".002")
assert 4 / L0**2 + Q(".694") - Q(".0329") * 22 < -Q(".02")

L, c = Q(1100), Q(".44")
assert upper(Q(".69")) < 2 and 1600 * Q(".69") - Q(".01") > L
assert 40 * Q(".69") - Q(".025") * Q(".01") > Q("27.59")
assert c * Q(".8") < Q(".4") and c * (1 + Q(".01") / L) < Q(".441")
assert lower(Q("27.59") / 8 - Q(".00625")) * Q(".033") > 1
assert Q(".033") / Q(".75") == Q(".044")
check_regular(L, Q(".044"), c, Q(1))
assert 4 / L**2 + Q(".694") + Q("6.06") * Q(".033") - Q(".059") * 22 < -Q(".1")
print("Sizes, selector bias and middle estimates passed")

# Linear identities checked on every coordinate vector. The second is affine
# in delta, so it suffices to check both endpoints, including the limit.
weights = [Q(j, 480000000) for j in
           (47610000, 56720000, 21460000, 60300000, 35940000, 27850000, 36161232)]
assert min(weights) >= 0 and min(weights[0], weights[-1]) > Q(".07")
for delta in map(Q, (".077", ".1", ".125")):
    a, z = Q(".5") + delta, Q(".125") - delta
    first = delta == Q(".077")
    xi = Q(".0126641") if first else Q(".004")
    gamma = Q(".176") if first else 2 * delta + z / 4
    short = (1 - 6 * delta) / 16
    assert xi < short and Q(".176") <= gamma <= Q(".25")
    assert (358 if first else 1600) * short >= 12
    assert (358 if first else 1600) * (1 - 3 * a / 2 - xi) > 43
    if not first:
        assert Q(".2") <= gamma and short > z / 2
    for i in range(9):
        r, g, h, u, v, s, C, B, ell = [Q(i == j) for j in range(9)]
        R, w, F, d = r + s - 2*h - 2*v, 2*r - 2*g - u, 2*h - B, u + C - B
        P, rho = 2*r - g - h - u - v, g + 2*h - C
        E = g + h - r - rho/2 + a*(u + v - d/2 - s) + (a/2 + xi)*s
        if first:
            slacks = (w, F, d, 2*r - g - 2*h - 2*v + s + C - B,
                      r + h - 2*v + s - 2*C, 2*r - u + 2*h - 4*C, s)
            assert E + gamma*P + sum(x*y for x, y in zip(slacks, weights)) == -Q(179, 24000)*r
        else:
            rhs = (-2*z*(r + R) - (Q(".5") - 2*delta)*(w + (2*v - s)/2)
                   - (R - ell + F + h + ell - C)/2 - delta*d - 2*(delta - xi)*s)
            assert 2*(E + 2*delta*P) == rhs
print("Dual identity and closed component identity passed")

# Weighted cycle counts and the residual mass.
beta, q = Q(1, 1024), Q(".62")
assert 358 * Q(".07") >= 10
assert Q(179, 24000) > Q(".00738") and lower(Q(".00738") * n0) > Q("6.24")
assert q + q**2/2 + beta*(q**2 + q**3)/(1 - beta*q) < Q(".813")
assert upper(Q(".813")) < q * Q("3.64") and 8 < Q("2.945") * lower(1 - beta/2)
assert Q("2.718") < lower(Q(1)) and upper(Q(2)) < 8
assert Q("3.64")**2 * Q("2.945") < Q(".85") * Q("2.718")**2 * Q("6.24")
assert Q(81, 4096) < Q(".85") and Q(81, 2**20) < Q(".85")
small = Q(1, 2**43) + Q(27, 2*4096**2)
small += sum(Q(fact(r+1)**3, fact(r)*4096**r) for r in range(3, 151))
ratio = Q(".85") * Q(152, 151)
assert ratio < 1
tail = 8 * 151 * Q(".85")**151 / (1 - ratio)
tail += Q(81, 4096)**151 / (1 - Q(81, 4096))
assert small < Q(".00000084") and tail < Q(".00000019")
assert small + tail < Q(".00000103")

# Falling factorials, pair truncation, and total error.
eps = Q(1, 10**12)
assert Q(8, 2**44) < eps and Q(1, 2**(358*3//4)) < eps
assert 1/(1 - eps) < 1 + 2*eps and Q(1, 2**17 * fact(17)) < eps
assert upper(Q(".5")) < Q("1.65") and Q(5, 2**358) < eps
assert Q("1.65") * (3*eps + (1 + 2*eps)*Q(".00000103")) + 2*eps < Q(".000002")
print("Weighted counts, factorial corrections and total error passed")
