"""Check all five side books and both 700-coordinate integers exactly."""

import argparse
import json
from pathlib import Path

from expand_factors import HERE, WIDTHS, load_books, read, score, v
from verify_continuation import strict_floor


def check(current_path):
    predecessor = read('witness.json')
    current = json.loads(current_path.read_text())
    prior_factors, prior_books, targets = load_books(predecessor)
    factors, books, new_targets = load_books(current)
    v.require(targets == new_targets, 'the two target neighborhoods are fixed')
    old_counts, new_counts = {}, {}
    print('width rows modified_factor_occurrences delta_size delta_outside')
    for k in WIDTHS:
        old, new = prior_books[k], books[k]
        v.require(len(old) == len(new), 'rectangles retain their row count')
        old_counts[k] = v.entire_code(old, prior_factors, *targets)
        new_counts[k] = v.entire_code(new, factors, *targets)
        for data, expected in ((predecessor, old_counts[k]), (current, new_counts[k])):
            counts = data['edits'][str(k)]
            v.require((counts['j'], counts['q']) == expected, 'exact side counts')
        changed = sum(prior_factors[a] != factors[b] for x, y in zip(old, new) for a, b in zip(x, y))
        print(k, len(new), changed, *(b - a for a, b in zip(old_counts[k], new_counts[k])))
    before, after = score(old_counts), score(new_counts)
    v.require(int(predecessor['M']) == before and int(current['M']) == after and after > before,
              'strict improvement with fixed terminal length')
    v.require([tuple(p) for p in current['profiles']] == v.branches(new_counts, True),
              'branch profiles')
    print('eligible factor types used by the two witnesses', len(prior_factors), len(factors))
    print('previous root numerator', strict_floor(before))
    print('new interval numerators (denominator 10^18)', strict_floor(after), strict_floor(after) + 1)
    print('terminal integer', after)
    return factors, books, old_counts, new_counts, before, after


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('witness', type=Path, nargs='?', default=HERE / 'witness.json')
    check(parser.parse_args().witness)
