"""Replay the same-row-size search in the fourteen-factor library."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations_with_replacement
import json
from math import prod
from pathlib import Path
import subprocess

from expand_factors import HERE, WIDTHS, load, read, score, v


def problem(rows, factors, targets):
    sizes = sorted(set(map(len, factors)))
    signatures = set()
    # Distinct choices have distinct products for every multiset of this width.
    for sizes_chosen in combinations_with_replacement(sizes, len(rows[0])):
        j = prod(sizes_chosen)
        v.require(j not in signatures, 'each row size determines its multiset of factor sizes')
        signatures.add(j)
    records = [(len(rows[0]), len(rows), len(factors), len(sizes))]
    for factor in factors:
        hist = Counter(int(y in targets[0]) + 2 * int(y in targets[1]) for y in map(v.sstar, factor))
        v.require(not hist[0], 'every transformed factor word hits a target class')
        records.append((sizes.index(len(factor)), hist[1], hist[2]))
    for factor in factors:
        neighbors = v.nb(factor)
        records.append(tuple(int(bool(neighbors & other)) for other in factors))
    return '\n'.join(' '.join(map(str, row)) for row in [*records, *rows]) + '\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('width', type=int, choices=WIDTHS)
    parser.add_argument('--rounds', type=int, default=1)
    parser.add_argument('--binary', type=Path, default=HERE / 'reorder-search')
    parser.add_argument('--workers', type=int, default=1)
    parser.add_argument('--start', type=int, default=0)
    parser.add_argument('--stop', type=int)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    previous, current = read('previous-witness.json'), read('witness.json')
    factors, _, books, targets = load(previous, current)
    width = args.width
    original = rows = list(books[width])
    counts = {int(k):(z['j'],z['q']) for k,z in current['edits'].items()}
    stop = len(rows) if args.stop is None else args.stop
    v.require(0 <= args.start < stop <= len(rows) and args.workers >= 1, 'valid row range')
    workers = min(args.workers, stop - args.start)
    boundaries = [args.start + (stop - args.start) * j // workers for j in range(workers + 1)]
    ranges = list(zip(boundaries, boundaries[1:]))
    near = list(map(v.nb, factors))
    confusable = [[bool(a & b) for b in factors] for a in near]
    for lap in range(1, args.rounds + 1):
        print(f'width {width}, round {lap}', flush=True)
        inputs = problem(rows, factors, targets)

        def run(span):
            a, b = span
            command = [str(args.binary.resolve()), str(a), str(b)]
            result = subprocess.run(command, input=inputs, text=True, stdout=subprocess.PIPE, check=True)
            return [tuple(map(int, line.split())) for line in result.stdout.splitlines()]

        with ThreadPoolExecutor(max_workers=workers) as executor:
            proposals = [edit for shard in executor.map(run, ranges) for edit in shard]
        if not proposals:
            break
        rows = list(rows)
        increase = 0
        accepted = []
        for i, gain, *row in sorted(proposals, key=lambda edit: (-edit[1], edit[0])):
            v.require(sorted(map(lambda a: len(factors[a]), row)) ==
                      sorted(map(lambda a: len(factors[a]), rows[i])), 'equal-size row combination')
            if any(all(confusable[a][b] for a, b in zip(row, other)) for other in accepted):
                continue
            rows[i] = tuple(row)
            accepted.append(rows[i])
            increase += gain
        j, q = counts[width]
        target = j, q + increase
        v.require(v.entire_code(rows, factors, *targets) == target, 'exact separation and side counts')
        before = score(counts)
        counts[width] = target
        v.require(score(counts) > before, 'terminal gain')
        print(f'width {width}, round {lap}, outside gain {increase}', flush=True)
        patch = [[i, list(row)] for i, (old, row) in enumerate(zip(original, rows)) if old != row]
        args.output.write_text(json.dumps(dict(width=width, edits=patch, jq=target,
                                     M=str(score(counts))), separators=(',', ':')) + '\n')


if __name__ == '__main__':
    main()
