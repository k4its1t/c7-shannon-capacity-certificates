"""Find exact lexicographic local improvements to individual factors."""

from collections import defaultdict
from functools import cache
from itertools import combinations

from expand_factors import FactorSearch, UNIVERSE, main, point_outside, set_bits, v


COORDINATES = list(map(v.decode, UNIVERSE))


@cache
def separate(a, b):
    return any((x - y) % 7 in (2, 3, 4, 5) for x, y in zip(COORDINATES[a], COORDINATES[b]))


def blocker_unions(masks, radius):
    # A strict union adds at least one new blocker. A full-budget mask can
    # join only a subset of itself and thus cannot contribute to a new union.
    basis = {mask for mask in masks if 0 < mask.bit_count() < radius}
    scopes = set(masks) | {0}
    frontier = basis
    while frontier:
        frontier = {a | b for a in frontier if a.bit_count() < radius for b in basis
                    if (a | b).bit_count() <= radius and (a | b) not in scopes}
        scopes.update(frontier)
    return sorted(scopes)


class FactorExchanges(FactorSearch):
    def __init__(self, targets, radius):
        super().__init__(targets)
        self.radius = radius

    @cache
    def blocker_map(self, factor):
        words = sorted(factor)
        owners = [0] * len(UNIVERSE)
        for i, x in enumerate(words):
            bit = 1 << i
            for y in v.neighbors(x):
                if owners[y] >= 0:
                    mask = owners[y] | bit
                    owners[y] = mask if mask.bit_count() <= self.radius else -1
        eligible = v.mask(y for y, mask in enumerate(owners) if mask >= 0 and y not in factor)
        return words, owners, eligible

    @cache
    def exchanges(self, factor, forbidden):
        words, blockers, eligible = self.blocker_map(factor)
        by_blocker = defaultdict(list)
        for x in set_bits(eligible & ~forbidden):
            by_blocker[blockers[x]].append(x)
        witnesses = {}
        for mask in blocker_unions(by_blocker, self.radius):
            deleted = tuple(words[i] for i in set_bits(mask))
            pool = list(by_blocker.get(0, []))
            submask = mask
            while submask:
                pool.extend(by_blocker.get(submask, []))
                submask = (submask - 1) & mask
            for n in range(max(1, len(deleted)), min(self.radius + 1, len(pool)) + 1):
                for added in combinations(pool, n):
                    if not all(separate(min(a, b), max(a, b)) for a, b in combinations(added, 2)):
                        continue
                    covered = 0
                    for a in added:
                        covered |= blockers[a]
                    if covered != mask:
                        continue
                    delta = [0] * 4
                    for a in deleted:
                        delta[self.flags[a]] -= 1
                    for a in added:
                        delta[self.flags[a]] += 1
                    witnesses.setdefault(tuple(delta), (deleted, added))
        return witnesses

    def best(self, factor, forbidden, context):
        values = point_outside(context)
        best_gain, move = (0, 0), None
        for delta, edit in self.exchanges(factor, forbidden).items():
            gain = (sum(delta) * context[0], sum(n * v for n, v in zip(delta, values)))
            if gain > best_gain:
                best_gain, move = gain, edit
        return best_gain, move


if __name__ == '__main__':
    main(FactorExchanges, use_radius=True)
