"""Check the numerical implications of the two matching theorems.

Run with python verify.py. Only the standard library is needed.
All decisions use exact integers or Fractions. The checks cover the
scalar inequalities in main.tex, not the combinatorial arguments.
Positive margins are sufficient bounds, often rounded down in the paper.
"""
from fractions import Fraction as F
from math import factorial


def positive(name, margin):
    if margin <= 0:
        raise ArithmeticError(f"{name} has nonpositive margin {margin}")
    print(f"PASS {name} (margin {margin})")


def nonnegative(name, margin):
    if margin < 0:
        raise ArithmeticError(f"{name} has negative margin {margin}")
    print(f"PASS {name} (margin {margin})")


def affine_positive(name, intercept, slope, lower):
    """An affine function is positive on [lower, infinity)."""
    nonnegative(name + ", slope", slope)
    positive(name + ", lower endpoint", intercept + slope * lower)


# U=log2(k), v=log2(1/h). We assume U>=2048 and v<=U/64.
# For 0<h<=1, a/h <= A and a <= A.
U0 = 2048
V = F(1, 64)
L = F(1, 128)
A = F(1, 2**34)
B = A**3  # upper bound for beta
tau = F(1, 128)
theta = F(1, 256)
n = 25
zeta = F(1, 128)
m0 = F("0.99")
alpha0 = F("0.49")
lam = F("0.501")
f0 = F(7, 8)
f1 = F(9, 8)
one = F(1)

print("Width, rounding, and Fourier cost")
# log_2(U)/U decreases for U>=2048, and log_2(2048)=11.
positive("log2(U) <= U/128 at U0", L * U0 - 11)
# ceil(4/beta)+5+30 <= 4/beta + 36, with beta <= B.
positive("H+30 <= 8/beta after multiplication by beta", 8 - 4 - 36 * B)
affine_positive("k > 2^16 a^-6", -(16 + 6 * 34), 1 - 12 * V, U0)
positive("40 < 2^6", 2**6 - 40)
affine_positive("k > 40 U^2 a^-3", -(6 + 3 * 34), 1 - 2 * L - 6 * V, U0)
affine_positive("q >= k > 2^25 (H+1) h^-5", -(25 + 3 + 3 * 34), 1 - 11 * V, U0)
positive("tau hq > 4", tau * 2**25 - 4)
# For z>=4, floor(z)>=z-1>=3z/4.
affine_positive("floor(z) >= 3z/4 for z>4, evaluated at lower bound",
                -1, F(1, 4), tau * 2**25)
# Lambda=6 U sqrt(k). The cost 1000 Lambda(1+M^50)/(hk)
# is at most 12000 U 2^150 h^-26 / sqrt(k).
positive("12000 < 2^14", 2**14 - 12000)
affine_positive("Fourier cost < 1 in binary logarithms",
                -(14 + 3 * 2 * n), F(1, 2) - L - (n + 1) * V, U0)
nonnegative("lattice variance coefficient", 13 - (1 + 1 + 2 + 9))
positive("obstruction variance at k=4096", F("0.49")**2 * 64 - 13)
# p=k/alpha+1, log p <= log_2 p <= U+2, sqrt(p) <= 2 sqrt(k).
positive("p < 3k at alpha > .49", 3 - 1 / alpha0 - F(1, U0))
affine_positive("2(U+3) < 6U", -6, 6 - 2, U0)
positive("k^(-1/64) <= 1/2 in binary logarithms", V * U0 - 1)
positive("k^(1/128) >= 2 in binary logarithms", L * U0 - 1)

print("Matching size, bad heads, path lengths, and augmentation")
positive("m >= .99k", 1 - B / 256 - m0)
positive("l <= am, after dividing by ak", m0 - A**2 / 256)
positive("beta m >= 2000(H+30), scaled by beta", m0 * 2**16 - 2000 * 8)
positive("3ak/4 <= am", m0 - F(3, 4))
positive("q < 3m in the dense regime", 3 * m0 * alpha0 - 1)
positive("prime variance coefficient", 32 - 13 / m0**3)
positive("prime fraction of bad columns <= a", 1 - F(32, 256))
positive("abelian fraction of bad columns <= a", 40 * m0**2 - 36)
positive("(h-7a-gamma)/h > 1/2", 1 - 7 * A - F(3, 8) - F(1, 2))
positive("h/2 > beta", F(1, 2) - B)
# H>=5. Since beta m >= 2000(H+30), beta m/4 >= 500(H+30).
affine_positive("beta m/4 > H > 1+4/beta", 500 * 30, 500 - 1, 5)
affine_positive("beta m/4 > 3(12H+130)", 500 * 30 - 390, 500 - 36, 5)
affine_positive("beta m - 1 > 2(10H+100)", 2000 * 30 - 201, 2000 - 20, 5)
affine_positive("12H+130-(H-5) >= 10H+101", 130 + 5 - 101, 12 - 1 - 10, 5)
affine_positive("5(H+2)+6 < 10H+100", 100 - 16, 10 - 5, 5)
affine_positive("22am > 6", 22 * 2000 * 30 - 6, 22 * 2000, 5)
positive("low density gives the majority", 1 - alpha0 - F(1, 2) - 18 * A)
positive("lambda < .501", lam - F(1, 2) - 12 * A)

print("Weighted core and the alternative for twice a prime")
# 4/h+1 <= 5/h and D_*^3+1 <= 126/h^3.
nonnegative("ceiling coefficient for D_*", 5 - 4 - 1)
nonnegative("number of subintervals coefficient", 126 - 5**3 - 1)
nonnegative("sum of geometric weights", 6 - 2 / (1 - F(2, 3)))
positive("stable gap length divided by H+1", F(3, 8) * tau * 2**25 / 126 - 4)
positive("first crossing retains > .79 hq", 1 - F(1, 8) - 10 * tau - F(".79"))
positive("total lost fraction < 1/8", F(1, 8) - 12 * tau / F(".79"))
positive("two masks gap length divided by H+1", F(3, 4) * tau * 2**25 / 3 - 4)
positive("two masks loss fraction < 1/8", F(1, 8) - 8 * tau)

print("Polynomial, Fourier recurrence, and complement average")
positive("f <= (9/8)hq", f1 - 1 - A)
positive("c > .30 hq", (F(5, 8) - 4 * A) * m0 * alpha0 - F(".30"))
positive("c > 2T", F(".30") - 2 * tau)
positive("f > T", f0 - tau)
positive("theta < T/f", F(3, 4) * tau / f1 - theta)
nonnegative("theta = (1/16)^2", -abs(theta - F(1, 16)**2))
nonnegative("4n sqrt(theta) = 9(25/36)", -abs(4 * n * F(1, 16) - 9 * F(25, 36)))
positive("degree-four sum for exp(25/36) exceeds 2",
         sum(F(25, 36)**i / factorial(i) for i in range(5)) - 2)
nonnegative("4/2^9 <= zeta", zeta - F(4, 2**9))
positive("polynomial derivative coefficient", 8 - 4 / (1 - theta))
positive("8 n^2 theta > 1", 8 * n**2 * theta - 1)
positive("c/f <= 2/h", 2 - 1 / f0)
root_h, root_two = F(".715"), F("1.415")
positive("sqrt(.51) < .715", root_h**2 - F(".51"))
positive("sqrt(2) < 1.415", root_two**2 - 2)
positive("recurrence after multiplying by sqrt(h)",
         8 - 2 * ((1 + theta) * root_h + 2 * root_two) / (1 - theta) - root_h)
eps = F(".001")
positive("error of polynomial average on W", eps - A - 80 * n**2 * A)
positive("error of truncated sum on W, divided by hq",
         eps - A - 5 * A / (F(3, 4) * tau))
positive("error of average on complement",
         lam + 6 * eps - (lam + 2 * eps) / (1 - zeta))
positive("lambda + .007 < .51", F(".51") - lam - 7 * eps)

print("Inverse theorem, fibres, and final switch")
deficit = f0 - F(".51")
nonnegative("deficit >= .365 hq", deficit - F(".365"))
positive("deficit > 2T", deficit - 2 * tau)
positive("stabilizer has index < 4/h", 4 - 1 / deficit)
b = F(".518")
k0 = F(".867")
positive("B_* < .518 hq", b - F(".51") - tau)
positive("uK > .867 hq", f0 - tau - k0)
positive("three cosets excluded", F(2, 3) * k0 - b)
positive("hd > 1 for two cosets", 1 - b)
positive("one fibre has > .40K elements", 1 - b / k0 - F(".40"))
positive("outlier coefficient < 3/2", F(3, 2) - b / F(".40"))
positive("old colours outside D exceed .36 hq",
         f0 - A - lam - 7 * eps - F(".36"))
print("All scalar checks passed.")
