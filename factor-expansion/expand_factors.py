"""Search for new factors by editing individual five-coordinate words."""

import argparse
from collections import defaultdict
from functools import cache
import json
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
PUBLISHED = HERE / 'published'
if not PUBLISHED.is_dir():
    PUBLISHED = HERE.parent / 'c7-continuation/release'
sys.path.insert(0, str(PUBLISHED))
from verify_continuation import WIDTHS, load, read, score, v


UNIVERSE = range(7**5)


def set_bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


@cache
def neighborhood(factor):
    return v.mask(v.nb(factor))


@cache
def words_mask(factor):
    return v.mask(factor)


def multiply(a, b):
    return tuple(x * y for x, y in zip(a, b))


def point_outside(context):
    mass, nonempty, single, signed = context
    return (mass, mass - nonempty + (single - signed) // 2,
            mass - nonempty + (single + signed) // 2, mass - nonempty)


def load_books(witness):
    labels = v.families()
    factors = list(map(frozenset, labels.values()))
    label_ids = dict(zip(v.LABELS, range(7)))
    books = {k: tuple(map(tuple, v.expanded(k, factors, label_ids, witness['edits'][str(k)])))
             for k in WIDTHS}
    return factors, books, (v.nb(labels['N']), v.nb(labels['A'] | labels['D']))


class FactorSearch:
    def __init__(self, targets):
        self.flags = []
        for x in UNIVERSE:
            y = v.sstar(x)
            self.flags.append(int(y in targets[0]) + 2 * int(y in targets[1]))

    @cache
    def statistics(self, factor):
        a, b, c, d = (sum(self.flags[x] == flag for x in factor) for flag in range(4))
        return a + b + c + d, b + c + d, b + c, b - c

    @cache
    def buckets(self, factor):
        # The only removal that frees a word with a single blocker is its blocker.
        owners = [-1] * len(UNIVERSE)
        for x in factor:
            for y in v.neighbors(x):
                owners[y] = x if owners[y] == -1 else -2
        buckets = defaultdict(list)
        for y, owner in enumerate(owners):
            if y not in factor and owner >= -1:
                buckets[(-1 if owner == -1 else self.flags[owner], self.flags[y])].append(y)
        return {kind: v.mask(words) for kind, words in buckets.items()}, owners

    @cache
    def free_words(self, factor, forbidden):
        buckets, owners = self.buckets(factor)
        out = []
        for (old_flag, new_flag), group in buckets.items():
            free = group & ~forbidden
            if free:
                x = (free & -free).bit_length() - 1
                out.append((old_flag, new_flag, owners[x], x))
        return out

    def best(self, factor, forbidden, context):
        contributions = point_outside(context)
        best_gain, move = (0, 0), None
        for old_flag, new_flag, old, new in self.free_words(factor, forbidden):
            if old == -1:
                gain = context[0], contributions[new_flag]
            else:
                gain = 0, contributions[new_flag] - contributions[old_flag]
            if gain > best_gain:
                best_gain, move = gain, (() if old == -1 else (old,), (new,))
        return best_gain, move

    def occurrences(self, rows, factors):
        width = len(rows[0])
        same_block = [[bool(neighborhood(a) & words_mask(b)) for b in factors] for a in factors]
        present = [[0] * len(factors) for _ in range(width)]
        for i, row in enumerate(rows):
            for t, a in enumerate(row):
                present[t][a] |= 1 << i
        touches = [[sum(m for m, near in zip(p, test) if near) for test in same_block] for p in present]
        stats = [self.statistics(factor) for factor in factors]
        universe = (1 << len(rows)) - 1

        @cache
        def forbidden_for(ids):
            mask = 0
            for a in ids:
                mask |= neighborhood(factors[a])
            return mask

        for i, row in enumerate(rows):
            prefix_bits = [universe ^ (1 << i)]
            prefix_weights = [(1, 1, 1, 1)]
            for t, a in enumerate(row):
                prefix_bits.append(prefix_bits[-1] & touches[t][a])
                prefix_weights.append(multiply(prefix_weights[-1], stats[a]))
            suffix_bits = universe
            suffix_weights = (1, 1, 1, 1)
            for t in reversed(range(width)):
                a = row[t]
                required = prefix_bits[t] & suffix_bits
                ids = tuple(b for b, mask in enumerate(present[t]) if mask & required)
                forbidden = forbidden_for(ids)
                context = multiply(prefix_weights[t], suffix_weights)
                yield i, t, factors[a], forbidden, context
                suffix_bits &= touches[t][a]
                suffix_weights = multiply(stats[a], suffix_weights)

    def pass_once(self, rows, factors):
        proposals_by_row = {}
        for i, t, factor, forbidden, context in self.occurrences(rows, factors):
            gain, move = self.best(factor, forbidden, context)
            if move is not None and (i not in proposals_by_row or gain > proposals_by_row[i][0]):
                proposals_by_row[i] = gain, i, t, move
        proposals = list(proposals_by_row.values())

        rows = list(rows)
        factors = list(factors)
        ids = {factor: i for i, factor in enumerate(factors)}
        accepted = []
        delta_j = delta_q = 0

        @cache
        def separated(a, b):
            return not neighborhood(factors[a]) & words_mask(factors[b])

        for gain, i, t, (old, new) in sorted(proposals, key=lambda p: (p[0], -p[1]), reverse=True):
            edited = (factors[rows[i][t]] - set(old)) | set(new)
            if edited not in ids:
                ids[edited] = len(factors)
                factors.append(edited)
            row = rows[i][:t] + (ids[edited],) + rows[i][t + 1:]
            if not all(any(separated(a, b) for a, b in zip(row, fixed)) for fixed in accepted):
                continue
            rows[i] = row
            accepted.append(row)
            delta_j += gain[0]
            delta_q += gain[1]
        return tuple(rows), factors, (delta_j, delta_q), len(proposals), len(accepted)


def main(search_factory=FactorSearch, use_radius=False):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('width', type=int, choices=WIDTHS)
    parser.add_argument('--rounds', type=int, default=12)
    parser.add_argument('--witness', type=Path)
    parser.add_argument('--output', type=Path, required=True)
    if use_radius:
        parser.add_argument('--radius', type=int, choices=range(2, 6), default=2)
    args = parser.parse_args()
    current = json.loads(args.witness.read_text()) if args.witness else read('witness.json')
    if not args.witness:
        # Preserve the published numbering, which includes predecessor factors.
        factors, _, books, targets = load(read('previous-witness.json'), current)
    else:
        factors, books, targets = load_books(current)
    width = args.width
    original = rows = books[width]
    counts = {int(k): (z['j'], z['q']) for k, z in current['edits'].items()}
    search = search_factory(targets, args.radius) if use_radius else search_factory(targets)
    for round_number in range(1, args.rounds + 1):
        rows, factors, delta, proposals, accepted = search.pass_once(rows, factors)
        print(f'{width} round {round_number}, proposed {proposals}, accepted {accepted}, '
              f'delta {delta}, factors encountered {len(factors)}', flush=True)
        if not accepted:
            break
        updated = tuple(x + dx for x, dx in zip(counts[width], delta))
        # Only used factors need a geometry check.
        used = set(a for row in rows for a in row)
        check_factors = [factors[i] for i in sorted(used)]
        encode = {a: i for i, a in enumerate(sorted(used))}
        encoded = [tuple(encode[a] for a in row) for row in rows]
        v.require(v.entire_code(encoded, check_factors, *targets) == updated, 'replayed side counts')
        before = score(counts)
        counts[width] = updated
        v.require(score(counts) > before, 'terminal size increases')
        patches = [[i, t, sorted(factors[b])] for i, (old, new) in enumerate(zip(original, rows))
                   for t, (a, b) in enumerate(zip(old, new)) if a != b]
        args.output.write_text(json.dumps(dict(width=width, edits=patches,
                                    jq=updated, M=str(score(counts))), separators=(',', ':')) + '\n')


if __name__ == '__main__':
    main()
