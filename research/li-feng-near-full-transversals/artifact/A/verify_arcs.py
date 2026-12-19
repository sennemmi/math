"""Exact scalar checks for the arc bounds and the free-palette theorem.

Run with Python 3.10 or later. Only the standard library is needed.
The small-group computations check the two-slot formula and a subfamily
of four-slot components independently of the endpoint inequalities.
"""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, factorial

if not __debug__:
    raise RuntimeError("Run this certificate with assertions enabled.")


def exp_low(x):
    """Lower bound from terms of degrees 0 through 48."""
    assert x >= 0
    return sum(Q(x)**j / factorial(j) for j in range(49))


def exp_high(x):
    """Upper bound from the same sum and a geometric remainder."""
    assert 0 <= x < 50
    return exp_low(x) + Q(x)**49 / factorial(49) / (1 - Q(x) / 50)


LOG2_LO, LOG2_HI = Q(".69314"), Q(".69315")
SMALL = Q("248.13")


def entropy():
    # All polynomial/exponential ratios used below decrease from the endpoint.
    L = SMALL
    assert exp_high(LOG2_LO) < 2 < exp_low(LOG2_HI)
    assert 358*LOG2_LO - Q(".01") > L
    assert 358*Q(".28") > 10 and Q(1024, 1023) < Q("1.01")
    assert exp_high(Q("5.5")) < L < exp_low(Q("5.52"))
    assert 1 + LOG2_HI + Q(".01") < Q("1.71")
    assert Q(7, 2)*(Q("1.71") + 5*Q("5.52")) < Q(".415")*L
    assert Q(".415")/2 < Q(".21")
    # If s > m/(2L), then s > exp(L)/(2 L^5).
    assert exp_low(L) > 2*10**9*L**5
    assert (1 - Q(1, 10**9))*(L-1) > Q(".994")*L
    # 1.5*t/m <= 1.5*(N/k)^.72*L^4*exp(-.28 L).
    assert exp_low(Q(".28")*L)*Q(".00001") > Q("1.5")*Q("1.01")*L**4
    assert Q(".00001")/LOG2_LO < Q(".00003")
    assert Q(".21") + Q(".00001") < Q(".44")*LOG2_LO
    assert Q(".415")/Q(".994") + Q(".00003") < Q(".44")
    assert Q(".06")*LOG2_LO > Q(1, 32)
    assert exp_low(5) > 100 and exp_low(L) > 32*L**4*(L+5)
    print("High frequencies passed for L >= 248.13 and t <= N^.72")


def sparse():
    # Coefficients in the pointwise recurrence for 2 <= v <= K/100.
    for eta, c in [(Q(".4"), Q("1.30")), (Q(0), Q("1.01"))]:
        assert c*c*(1-eta)*Q(".99") > 1
        assert 2/(1-eta) <= Q(10, 3)
    # x = 1/v <= 1/2. (1+x)^2(1-x) >= 1, and the product
    # ((1+10*x/3)(1+x)(1+x/100)-1)/x increases with x.
    x = Q(1, 2)
    assert 1-x-x*x > 0
    assert (1+Q(10, 3)*x)*(1+x)*(1+x/100) < 1+10*x
    # Gamma estimate. R=sqrt(m/k), H=k-m+1, lambda=sqrt(m/H).
    L = SMALL
    assert Q("1.001")**2*(1-1/L**4) > 1
    assert Q("1.001")/L**2 < Q(".001")
    assert Q("1.001")/(3*Q(".999")) < Q(".34")
    assert Q("1.01") + Q(".34") + Q(".001") < Q("1.4")
    # Combining the pointwise and square-moment bounds on a prescribed set.
    assert 2*Q("1.30")+Q("1.01") == Q("3.61")
    assert Q("1.30")+Q("1.4")+Q(13, 4096) < 5
    assert 6*Q("1.01") == Q("6.06")
    assert 3*Q("1.01")+Q(35, 4096)+1/L**2 < 4
    print("Sparse recurrence and second moment constants passed")


def tables(moduli):
    group = list(product(*(range(d) for d in moduli)))
    indices = {x: i for i, x in enumerate(group)}
    add = [[indices[tuple((a+b) % d for a, b, d in zip(x, y, moduli))]
            for y in group] for x in group]
    return add, [row.index(0) for row in add]


def pairs(add, neg):
    """Sum the inverse-frequency product by counting ordered differences."""
    N = len(add)
    group = set(range(N))
    checks = 0
    for t in range(1, N):
        k = N-t
        data = []
        for X in combinations(range(N), t):
            def histogram(subset, distinct):
                bins = [0]*N
                for x, y in product(subset, repeat=2):
                    if not distinct or x != y:
                        bins[add[x][neg[y]]] += 1
                return bins
            data.append((histogram(X, False), histogram(group-set(X), True)))
        for (X, front), (Y, back) in product(data, repeat=2):
            energy = sum(a*b for a, b in zip(X, Y))
            # Orthogonality over nontrivial characters gives N*1_{d+e=0}-1.
            equal = sum(front[d]*back[neg[d]] for d in range(N))
            observed = -N*(N*equal-(k*(k-1))**2)
            expected = -(k*k*(N-1-2*t)+N*energy-t**4)
            assert Q(observed, 2*N**4) == Q(expected, 2*N**3)
            assert energy <= t**3
            checks += 1
    assert checks == comb(2*N, N)-2
    return checks


def four_subset(add):
    """Only the all-good four-slot subfamily with one shared pairing.

    The other front has a crossing pairing or one of six four-cycles.
    The paper includes further components in the full coefficient h_4.
    """
    N = len(add)
    def cycles(sigma):
        todo, result = set(range(4)), []
        while todo:
            start = min(todo)
            j = start
            block = []
            while j in todo:
                todo.remove(j)
                block.append(j)
                j = sigma[j]
            result.append(tuple(block))
        return result

    choices = [cycles(p) for p in permutations(range(4)) if all(i != p[i] for i in range(4))]
    assert len(choices) == 9 and sum(len(q) == 2 for q in choices) == 3
    total = 0
    for word in product(range(1, N), repeat=4):
        def valid(cycle):
            value = 0
            for i in cycle:
                value = add[value][word[i]]
            return value == 0
        # A shared pairing is chosen for the third and one of the front
        # permutations. The other front may use any different valid choice.
        accepted = [c for c in choices if all(valid(block) for block in c)]
        for pairing in accepted:
            if len(pairing) == 2:
                total += 2*N**4*sum((-N)**len(c) for c in accepted if c != pairing)
    assert Q(total, factorial(4)*N**8) == Q((N-1)*(3-2*N), 2*N**3)


if __name__ == "__main__":
    entropy()
    sparse()
    groups = [(2,), (3,), (4,), (2, 2), (5,), (6,), (7,), (8,), (4, 2), (2, 2, 2), (9,), (3, 3)]
    tests = 0
    for moduli in groups:
        addition, negatives = tables(moduli)
        tests += pairs(addition, negatives)
        four_subset(addition)
    print(f"Passed {tests} ordered hole pairs and {len(groups)} four-slot subfamily sums")
