"""Cross-check the local search routines against straightforward enumeration."""

from collections import defaultdict
from itertools import combinations, product
from math import prod
from random import Random

from exact_small_factors import optimum_profiles
from expand_factors import load, read, set_bits, v
from factor_exchanges import blocker_unions
from verify_continuation import value


def check_profiles():
    random = Random(20261204)
    for n in range(1, 12):
        for _ in range(24):
            adj = [0] * n
            for a, b in combinations(range(n), 2):
                if random.randrange(3) == 0:
                    adj[a] |= 1 << b
                    adj[b] |= 1 << a
            flags = [random.randrange(4) for _ in adj]
            actual_size, actual = optimum_profiles(range(n), adj, flags)
            expected_size, expected = -1, set()
            for mask in range(1 << n):
                size = mask.bit_count()
                if size < expected_size or any(adj[i] & mask for i in set_bits(mask)):
                    continue
                if size > expected_size:
                    expected_size, expected = size, set()
                expected.add(tuple(sum(flags[i] == t for i in set_bits(mask)) for t in range(4)))
            v.require(actual_size == expected_size and set(actual) == expected, 'full independent profiles')
            for h, members in actual.items():
                v.require(all(not (adj[i] & (1 << j)) for i, j in combinations(members, 2)) and
                          tuple(sum(flags[i] == t for i in members) for t in range(4)) == h,
                          'profile representatives')
    print('264 small graphs agree with subset enumeration')


def check_blocker_unions():
    random = Random(20261204)
    for radius in range(2, 6):
        for _ in range(60):
            masks = {random.randrange(128) for _ in range(9)}
            masks = {m for m in masks if m.bit_count() <= radius}
            expected = set()
            for k in range(len(masks) + 1):
                for parts in combinations(masks, k):
                    union = 0
                    for part in parts:
                        union |= part
                    if union.bit_count() <= radius:
                        expected.add(union)
            v.require(set(blocker_unions(masks, radius)) == expected, 'blocker union search')
    print('240 blocker systems agree with subset enumeration')


def check_reordering():
    factors, _, books, targets = load(read('previous-witness.json'), read('witness.json'))
    masses = list(map(len, factors))
    scores = value(factors, targets)
    relationships = [[bool(a & b) for b in factors] for a in map(v.nb, factors)]
    for k in (4, 5):
        rows = books[k]
        best = defaultdict(lambda: [0, None])
        columns = [[sum(1 << i for i, row in enumerate(rows) if near[row[t]])
                    for near in relationships] for t in range(k)]
        active = (1 << len(rows)) - 1
        known_masses = {prod(masses[a] for a in w) for w in rows}
        alternatives = 0
        for candidate in product(range(len(factors)), repeat=k):
            conflicts = active
            for t, a in enumerate(candidate):
                conflicts &= columns[t][a]
            if conflicts.bit_count() > 1:
                continue
            j = prod(masses[a] for a in candidate)
            if j not in known_masses:
                continue
            if conflicts:
                i = conflicts.bit_length() - 1
                old = rows[i]
                if candidate == old or scores(old)[0] != j:
                    continue
                alternatives += 1
                v.require(scores(candidate)[1] <= scores(old)[1], 'same-size alternative with one blocker')
            else:
                alternatives += 1
                if scores(candidate)[1] > best[j][0]:
                    best[j] = [scores(candidate)[1], candidate]
        for old in rows:
            j, q = scores(old)
            v.require(best[j][0] <= q, 'same-size alternative with no blocker')
        print(k, 'brute same-size alternatives', alternatives)


if __name__ == '__main__':
    check_profiles()
    check_blocker_unions()
    check_reordering()
