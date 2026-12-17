"""Compile independently replayed patch files into a geometric witness."""

import argparse
import json
from pathlib import Path

from expand_factors import WIDTHS, load_books, read, score, v
from verify_continuation import strict_floor


def sparse(factors, books, counts):
    initials = dict(zip(v.LABELS, range(len(v.LABELS))))
    edits = {}
    for k in WIDTHS:
        source = v.SPEC['codes'][str(k)]
        v.require(len(source) == len(books[k]), 'addressable row count')
        changed = [(i, t, a) for i, (original, row) in enumerate(zip(source, books[k]))
                   for t, (label, a) in enumerate(zip(original, row)) if initials[label] != a]
        used = sorted({a for _, _, a in changed})
        ids = {a: i for i, a in enumerate(used)}
        j, q = counts[k]
        edits[str(k)] = dict(sets=[sorted(factors[a]) for a in used],
                             edits=[[i, t, ids[a]] for i, t, a in changed], j=j, q=q)
    return edits


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('patch', type=Path, nargs='*')
    parser.add_argument('--base', type=Path)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    current = json.loads(args.base.read_text()) if args.base else read('witness.json')
    factors, books, targets = load_books(current)
    index = {f: i for i, f in enumerate(factors)}
    claims = {k: (current['edits'][str(k)]['j'], current['edits'][str(k)]['q']) for k in WIDTHS}
    changed = set()
    for path in args.patch:
        patch = json.loads(path.read_text())
        k = patch['width']
        v.require(k in WIDTHS and k not in changed, 'each patch addresses a distinct existing book')
        changed.add(k)
        rows = list(map(list, books[k]))
        for i, t, codes in patch['edits']:
            f = frozenset(codes)
            if f not in index:
                index[f] = len(factors)
                factors.append(f)
            rows[i][t] = index[f]
        books[k] = tuple(map(tuple, rows))
        claims[k] = tuple(patch['jq'])
    counts = {}
    for k in WIDTHS:
        counts[k] = v.entire_code(books[k], factors, *targets)
        v.require(counts[k] == claims[k], 'replayed count matches patch')
        old = current['edits'][str(k)]
        j, q = counts[k]
        print(k, len(books[k]), 'delta', (j - old['j'], q - old['q']))
    number = score(counts)
    if changed:
        v.require(number > int(current['M']), 'terminal cardinality improves')
    endpoint = strict_floor(number)
    witness = dict(edits=sparse(factors, books, counts), profiles=v.branches(counts, True), M=str(number))
    args.output.write_text(json.dumps(witness, separators=(',', ':')) + '\n')
    print('root enclosure numerators (denominator 10^18)', endpoint, endpoint + 1)
    print('cardinality', number)


if __name__ == '__main__':
    main()
