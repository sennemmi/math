"""Pure integer replay: no Lean, external packages, board enumeration, or writes.

All quantities in sections 1–4 of COMPOSITE_BOSS_FINALE.md are computed from
primitive lattice directions or the displayed scheduling estimates.
"""
from bisect import bisect_right
from fractions import Fraction as F
from itertools import accumulate
from math import gcd, isqrt

HEIGHT = 38
FIRST_UNRESTRICTED = 17


def directions(cap):
    by_height = [[] for _ in range(cap + 1)]
    for a in range(1, cap + 1):
        for b in range(-cap, cap + 1):
            if b and a != b and gcd(a, b) == 1:
                by_height[max(a, abs(b))].append((a, b))
    return by_height


DIRECTIONS = directions(HEIGHT)


def signed_profiles():
    """A profile stores a count and sorted twice-thresholds at each height."""
    for low in range(1, FIRST_UNRESTRICTED):
        for step in ([2] if low == 1 else range(1, 2 * low + 1)):
            table = []
            for h in range(low, HEIGHT + 1):
                ds = DIRECTIONS[h]
                outside = [2 * low * abs(a - b) + step * (a + abs(b))
                           for a, b in ds
                           if not (b > 0 if step == 1 else (a - b) % step == 0)]
                shave = sorted(2 * low * abs(a - b) + step * (a + abs(b))
                               for a, b in ds if step == 1 and b > 0)
                table.append((len(ds), sorted(outside), shave))
            yield low, table


PROFILES = tuple(signed_profiles())


def direction_budget(k, signed, normalized=True):
    """P[q] bounds the sum of q highest distinct nonidentity slope loads."""
    s = k - 1
    if not signed or not normalized:
        all_loads = []
        for h in range(1, HEIGHT + 1):
            count = sum(signed or b > 0 for _, b in DIRECTIONS[h])
            numerator = s if signed else s - 1
            all_loads.extend([1 + numerator // h] * min(s - len(all_loads), count))
            if len(all_loads) == s:
                break
        all_loads.extend([1 + s // (HEIGHT + 1)] * (s - len(all_loads)))
        return list(accumulate([0] + all_loads))
    p = [q * (1 + s // FIRST_UNRESTRICTED) for q in range(k)]
    for low, table in PROFILES:
        all_loads = []
        for h, (total, outside, shave) in enumerate(table, low):
            allowed = total - bisect_right(outside, 2 * s)
            shaved = bisect_right(shave, 2 * s)
            all_loads.extend([1 + s // h] * min(s - len(all_loads), allowed - shaved))
            all_loads.extend([1 + (s - 1) // h] * min(s - len(all_loads), shaved))
            if len(all_loads) == s:
                break
        all_loads.extend([1 + s // (HEIGHT + 1)] * (s - len(all_loads)))
        for q, value in enumerate(accumulate(all_loads), 1):
            if value > p[q]:
                p[q] = value
    return p


def minimum_partial(k):
    return k - (isqrt(4 * k + 1) - 1) // 2


def colour_load(m, p):
    z = (m + isqrt(m * m * (1 + 4 * p[m - 1]))) // 2
    while balanced_pairs(z, m) > m * p[m - 1]:
        z -= 1
    return min(m * m, z)


def balanced_pairs(count, colors):
    q, r = divmod(count, colors)
    return colors * q * (q - 1) + 2 * q * r


def column_tail(m, p, load):
    """Upper bound for the number of columns with at least load used cells."""
    if load <= 0:
        return m
    if load > m:
        return 0
    lo, hi = 1, m + 1
    while hi - lo > 1:
        q = (lo + hi) // 2
        if q * load * load - load * m <= m * p[q - 1]:
            lo = q
        else:
            hi = q
    while lo >= 2 and balanced_pairs(lo * load, m) > lo * p[lo - 1]:
        lo -= 1
    return lo


def best_repair(k, m, p):
    b = colour_load(m, p)
    t = [column_tail(m, p, load) for load in range(m + 2)]
    best = (-m, None)
    for c in range(m):
        c0 = m - 8 - 2 * t[c + 1]
        if c0 < 0:
            continue
        bottom = m - c - 18
        if bottom <= 0:
            continue
        r = m - 12 - t[bottom]
        if r < 0:
            continue
        high_rows = m if not r else min(m, (b - m) // r)
        slack = m - 1 - 2 * high_rows - t[c0 + 1]
        best = max(best, (slack, (r, c, c0, t[bottom], t[c + 1], t[c0 + 1])))
    return best


K_LOCAL, K_TAIL = 223, 450
B, CHANNEL, H = K_LOCAL - 1, 167, (K_LOCAL - 4)**2 // 8
N_COMPOSITE = CHANNEL * (B - 1) + H - 1


def certify_tail():
    m0 = K_TAIL - 22
    assert 21**2 < K_TAIL < 22**2
    scale = F(K_TAIL, m0)
    reciprocals = [F(1, h) for h in range(1, HEIGHT + 1)
                   for _ in DIRECTIONS[h]]
    p = list(accumulate([F(0)] + reciprocals))

    def estimate(q):
        return scale * (F(1, K_TAIL) + p[q] / q)

    beta, rr, c, c0 = F(33, 100), F(3, 4), F(12, 25), F(57, 100)
    eta, eta0, eta_h = F(1, 5), F(19, 200), F(1, 5)
    h_load = 1 - c - F(18, m0)
    assert beta**2 - beta / m0 > estimate(m0 - 1)
    for cap, rate in [(c, eta), (c0, eta0), (h_load, eta_h)]:
        q = (rate.numerator * m0 + rate.denominator - 1) // rate.denominator
        assert q >= 2 and 2 * q * cap > 1
        assert cap**2 - cap / q > estimate(q - 1)
    assert 2 * beta / rr + eta0 + F(1, m0) < 1
    assert 2 * eta + c0 + F(8, m0) < 1
    assert eta_h < 1 - rr - F(11, m0)
    print(f"signed analytic tail k >= {K_TAIL}: all seven inequalities exact")


def certify_square_range():
    summary = []
    for signed in [False, True]:
        weakest = (10**6, 0, 0)
        checked = 0
        for k in range(K_LOCAL, K_TAIL):
            p = direction_budget(k, signed)
            for m in range(minimum_partial(k), k):
                (slack, info) = best_repair(k, m, p)
                assert slack > 0, (signed, k, m, slack, info)
                weakest = min(weakest, (slack, k, m))
                checked += 1
            if k in (223, 224, 226, 250, 300, 400, 449) and signed:
                m = minimum_partial(k)
                print(f"signed k={k}, m={m}: B_cap={colour_load(m, p)}, "
                      f"slack/repair={best_repair(k, m, p)}")
        print(f"{'signed' if signed else 'positive'} checked (k,m)={checked}, "
              f"weakest (slack,k,m)={weakest}")
        summary.append(weakest)
    return summary


def norm_at_q(w, q):
    power = 0
    while w % q == 0:
        w //= q
        power += 1
    return power, w % q


def allowed_zero_pair(left, right, q):
    left, right = sorted((left, right))
    al, a = norm_at_q(left, q)
    bl, b = norm_at_q(right, q)
    return al != bl or (b - a) % q != 0 and (b + 2 * a) % q != 0


def safe_zero_pairs(zeros, q):
    unmatched = list(zeros)
    pairs = []
    while len(unmatched) >= 2:
        a = unmatched[0]
        for b in unmatched[1:]:
            if allowed_zero_pair(a, b, q):
                pairs.append((a, b))
                unmatched.remove(a)
                unmatched.remove(b)
                break
        else:
            for i, b in enumerate(unmatched[1:], 1):
                if any(allowed_zero_pair(b, c, q) for c in unmatched[i + 1:]):
                    unmatched[0], unmatched[i] = unmatched[i], unmatched[0]
                    break
            else:
                b = unmatched[1]
                for i, (x, y) in enumerate(pairs):
                    if not (allowed_zero_pair(a, x, q) and allowed_zero_pair(b, y, q)):
                        x, y = y, x
                        if not (allowed_zero_pair(a, x, q) and allowed_zero_pair(b, y, q)):
                            continue
                    pairs[i] = a, x
                    pairs.append((b, y))
                    del unmatched[:2]
                    break
                else:
                    raise AssertionError("zero pair augmentation")
    return pairs, unmatched


def schedule(n, a, sizes, q=CHANNEL, b=B):
    assert 0 <= a < H and sum(sizes) == n - a and max(sizes) <= b
    assert q <= b and 4 * q >= 3 * (b - 1)
    assert n - a >= q * (b - 1)
    zeros = list(range(q * (a // q + 1), n + 1, q))
    count = len(sizes)
    fixed = [[] for _ in sizes]
    priority = sorted(range(count), key=lambda i: -sizes[i])
    if len(zeros) <= count:
        for i, w in zip(priority, zeros):
            fixed[i].append(w)
    else:
        pair_count = len(zeros) - count
        pairs, unmatched = safe_zero_pairs(zeros, q)
        assert pair_count <= len(pairs) and sizes[priority[pair_count - 1]] >= 2
        used = set()
        for i, pair in zip(priority, pairs[:pair_count]):
            fixed[i].extend(pair)
            used.update(pair)
        for i, w in zip(priority[pair_count:], (w for w in zeros if w not in used)):
            fixed[i].append(w)
    remaining = iter(w for i in range(q - 1)
                     for residue in [pow(pow(-2, -1, q), i, q)]
                     for w in range(a + 1 + (residue - a - 1) % q, n + 1, q))
    for i, size in enumerate(sizes):
        need = size - len(fixed[i])
        assert 0 <= need <= b - 1
        fixed[i].extend(next(remaining) for _ in range(need))
    assert next(remaining, None) is None
    return fixed


def check_positive_ratios(group):
    counts = {}
    group = sorted(group)
    for i, high in enumerate(group):
        for low in group[:i]:
            g = gcd(high, low)
            ratio = (high // g, low // g)
            hit = counts.get(ratio, 0) + 1
            assert hit <= 2, (group, ratio)
            counts[ratio] = hit


def compositions(total, repeats):
    sizes = []
    for width in repeats:
        if total < width:
            break
        sizes.append(width)
        total -= width
    if total:
        sizes.append(total)
    return sizes


def certify_scheduling():
    q = CHANNEL
    assert all(q % d != 0 for d in range(2, isqrt(q) + 1))
    assert len({pow(-2, j, q) for j in range(q - 1)}) == q - 1
    assert B == 222 and H == 5995 and N_COMPOSITE == 42901
    assert 4 * q >= 3 * (B - 1) and 2 <= q <= B
    assert 3 * (F(1, q) + F(1, B - 1)) + F(1, B - 1) < F(1, 2)
    cases = [(N_COMPOSITE, H - 1, [B]),
             (N_COMPOSITE + 37, H - 155, [B, 1, 8, 215, 179, 212]),
             (N_COMPOSITE + 1001, 3, [222, 222, 21, 211, 204]),
             (N_COMPOSITE, H - 52, [29, 1, 221, 1, 7, 181])]
    checked = 0
    for n, a, widths in cases:
        sizes = compositions(n - a, iter(widths * (n - a)))
        ws = schedule(n, a, sizes)
        assert sorted(w for group in ws for w in group) == list(range(a + 1, n + 1))
        for group in ws:
            check_positive_ratios(group)
        checked += len(ws)
    print(f"q={q}, B={B}, H={H}, composite schedule N={N_COMPOSITE}")
    print(f"independent concrete schedule replay: {len(cases)} cases, {checked} actual classes")


if __name__ == "__main__":
    certify_square_range()
    certify_tail()
    certify_scheduling()
