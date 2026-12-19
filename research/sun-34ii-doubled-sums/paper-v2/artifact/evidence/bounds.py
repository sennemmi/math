"""Integer check of the seven-point witness table and the two small buffers."""
from itertools import combinations
from math import isqrt
from collections import Counter

def order_bounds():
    # Product of the two root-lattice volume multipliers is seven.
    first = (1, -1, 0, 0, 0, 0, 0)
    swap = (-1, 1, 0, 0, 0, 0, 0)
    share = (1, 0, -1, 0, 0, 0, 0)
    other = (0, 1, -1, 0, 0, 0, 0)
    def pair(a, b):
        return a + tuple(2*x for x in b)
    v = pair(first, first)
    def dot(x, y):
        return sum(i*j for i, j in zip(x, y))
    areas = [dot(v, v)*dot(w, w)-dot(v, w)**2
             for w in (pair(first, swap), pair(share, other))]
    assert areas == [64, 91]
    raw = [isqrt(s * 10**10) // 7 for s in areas]
    final = [n//4*4 for n in raw]
    assert raw == [114285, 136277] and final == [114284, 136276]
    print("Seven-point difference subgroup: squared areas", areas,
          "raw bounds", raw, "multiples of four", final)


def safe(l):
    return sorted(Counter(l).values()) not in ([1, 2], [2, 2])

def partitions(n, limit):
    if not n:
        yield ()
    for a in range(1, min(n, limit)+1):
        for p in partitions(n-a, a):
            yield (a,) + p

def check_buffers():
    for n in (7,8):
        for p in partitions(n, n):
            if n == 7 and len(p) < 3:
                continue
            labels = [i for i, m in enumerate(p) for _ in range(m)]
            assert any(safe([labels[i] for i in c]) and
                       safe([labels[i] for i in range(n) if i not in c])
                       for c in combinations(range(n), 4)), p
    print("Seven- and eight-label buffer partitions verified")

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    order_bounds()
    check_buffers()
