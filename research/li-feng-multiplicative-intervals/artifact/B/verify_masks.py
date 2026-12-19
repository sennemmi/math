"""Exhaust the intersection lemma on a finite list of cyclic examples.

This is a finite diagnostic. The proof in the manuscript uses digit
constraints and applies to arbitrary admissible subgroup indices.
"""
from itertools import combinations
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def check(q, cap):
    full = (1 << q) - 1
    masks = []
    for d in range(2, min(q, cap) + 1):
        if q % d:
            continue
        blocks = [sum(1 << j for j in range(i, q, d)) for i in range(d)]
        masks.extend((m, d) for m in blocks)
        masks.extend((a | b, d) for a, b in combinations(blocks, 2))
    # A strict transition reduces cardinality. Dynamic programming keeps
    # the maximum total index among all chains with the same intersection.
    levels = [dict() for _ in range(q + 1)]
    levels[q][full] = 0
    tested = states = 0
    for size in range(q, 0, -1):
        for current, budget in levels[size].items():
            states += 1
            assert budget * size <= 6 * q
            for mask, d in masks:
                tested += 1
                smaller = current & mask
                if smaller == current:
                    continue
                new_size = smaller.bit_count()
                assert 3 * new_size <= 2 * size
                if smaller:
                    levels[new_size][smaller] = max(
                        levels[new_size].get(smaller, 0), budget + d)
    return states, tested


def check_outlier():
    # F = even residues union {1}, V = even residues except zero.
    q, T = 16384, 64
    h = Q(1, 2)
    # For each x, a pair from the even subgroup exists for every v
    # exactly when x is even. The additional pair uses v = x - 1.
    V = set(range(2, q, 2))
    f, c = q // 2 + 1, len(V)
    counts = [(c if x % 2 == 0 else 0) + int((x - 1) % q in V)
              for x in range(q)]
    popular = {x for x, n in enumerate(counts) if n >= T}
    S = Q(sum(min(T, n) for n in counts), T)
    assert sum(counts) == f*c and popular == set(range(0, q, 2))
    assert min(f, c) >= T and f >= Q(7, 8)*h*q and 1 <= T <= h*q/128
    assert S == 8192 + Q(8191, 64) and S < Q(".51")*q
    assert S <= c + Q(".51")*h*q
    assert f > len(popular) and f - len(popular) == 1 < Q(3, 2)*T*h*2
    print("Truncated deficit example passed: one outlier before the core argument")


if __name__ == "__main__":
    check_outlier()
    a = Q(1, 256)
    assert 2**16 * a**-6 == 2**64 and Q(".42") < Q(1, 2) - 18*a
    assert 3*a/4 == Q(3, 1024)
    print("Sparse corollary example passed")
    total = checks = 0
    for q in [*range(2, 29), 30, 32, 36, 42, 48, 60, 72, 84, 120]:
        states, transitions = check(q, 12)
        total += states
        checks += transitions
    print("Cyclic examples with all divisor indices from 2 to 12")
    print(f"{total} nonempty intersections and {checks} transitions passed")
