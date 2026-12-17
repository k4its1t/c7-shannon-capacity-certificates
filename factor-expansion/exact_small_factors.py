"""Optimize any replacement in each one-factor domain of at most 64 words."""

from functools import cache

from expand_factors import FactorSearch, UNIVERSE, main, point_outside, set_bits, v


def profile_add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def optimum_profiles(vertices, neighbors, flags):
    """Return one independent set for each maximum-cardinality histogram."""
    unit = [tuple(int(flag == a) for a in range(4)) for flag in flags]
    zero = (0, 0, 0, 0)

    @cache
    def solve(remaining):
        if not remaining:
            return 0, {zero: 0}
        # Components separate completely. Their maxima combine by a sum of histograms.
        frontier = remaining & -remaining
        component = frontier
        while frontier:
            adjacent = 0
            for i in set_bits(frontier):
                adjacent |= neighbors[i]
            frontier = (adjacent & remaining) & ~component
            component |= frontier
        if component != remaining:
            x, left = solve(component)
            y, right = solve(remaining ^ component)
            return x + y, {profile_add(a, b): first | second
                           for a, first in left.items() for b, second in right.items()}

        pivot = max(set_bits(remaining), key=lambda i: (neighbors[i] & remaining).bit_count())
        bit = 1 << pivot
        without = remaining ^ bit
        n, excluded = solve(without)
        k, included = solve(without & ~neighbors[pivot])
        if n > k + 1:
            return n, excluded
        chosen = {profile_add(h, unit[pivot]): code | bit for h, code in included.items()}
        if n == k + 1:
            chosen.update(excluded)
        return k + 1, chosen

    number, profiles = solve((1 << len(vertices)) - 1)
    return number, {h: frozenset(vertices[i] for i in set_bits(code)) for h, code in profiles.items()}


class SmallDomainSearch(FactorSearch):
    def __init__(self, targets, limit):
        super().__init__(targets)
        self.limit = limit
        self.domains = set()
        self.examined = 0

    @cache
    def maximum(self, allowed):
        words = list(set_bits(allowed))
        near = [v.mask(i for i, y in enumerate(words) if x != y and y in v.neighbors(x)) for x in words]
        return optimum_profiles(words, near, [self.flags[x] for x in words])

    def best(self, factor, forbidden, context):
        allowed = ((1 << len(UNIVERSE)) - 1) ^ forbidden
        if allowed.bit_count() > self.limit:
            return (0, 0), None
        self.examined += 1
        self.domains.add(allowed)
        maximum, profiles = self.maximum(allowed)
        values = point_outside(context)
        before = sum(values[self.flags[x]] for x in factor)
        after, picked = max((sum(a * b for a, b in zip(profile, values)), profile)
                            for profile in profiles)
        gain = ((maximum - len(factor)) * context[0], after - before)
        if gain <= (0, 0):
            return (0, 0), None
        code = profiles[picked]
        return gain, (tuple(sorted(factor - code)), tuple(sorted(code - factor)))

    def pass_once(self, rows, factors):
        self.domains.clear()
        self.examined = 0
        result = super().pass_once(rows, factors)
        max_size = max((mask.bit_count() for mask in self.domains), default=0)
        print(f'{self.examined} occurrences, {len(self.domains)} domains, largest {max_size} words', flush=True)
        return result


if __name__ == '__main__':
    main(lambda targets: SmallDomainSearch(targets, 64))
