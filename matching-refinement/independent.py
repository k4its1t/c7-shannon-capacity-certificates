"""Second replay: translated cubes, signed counts and direct consumption totals."""
from collections import Counter
from itertools import combinations
from math import prod
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError('Run with assertions enabled')

# The two pinned C scanners are selected by argv[1] and argv[2] in cubes/bilateral.
anc, totals = map(Path, sys.argv[3:])
sys.path.insert(0, str(anc / 'audit'))
import bilateral as audit
import marked


def reflected_table(tree, reflected, aux, seed):
    # Evaluate the original binary rule on alternating orientations. This path
    # never calls the normalized rule or the polynomial recursion in trees.py.
    if tree == 1:
        counts, edges = seed
        if not reflected:
            return seed
        swap = aux['flip']
        return ({a: counts[swap[a]] for a in counts}, {swap[a] + swap[b] for a, b in edges})
    left, right = tree
    first, e = reflected_table(left, reflected, aux, seed)
    second, f = reflected_table(right, not reflected, aux, seed)
    first = dict(first, **{'*': (1, 0, 0)})

    def separates(p, q):
        return p[0] + q[0] in e or p[1] + q[1] in f

    bins, edges = {}, set()
    for a, words in aux['binary'].items():
        assert all(separates(p, q) for p, q in combinations(words, 2))
        for b, others in aux['binary'].items():
            if all(separates(p, q) for p in words for q in others):
                edges.add(a + b)
        bins[a] = tuple(sum(first[x][i] * second[y][i] for x, y in words) for i in range(3))
    return bins, edges


def joint_words(rows, frames, widths):
    assert all(len(r) == len(widths) for r in rows)
    for r, s in combinations(rows, 2):
        assert any(x + y in edges for (_, edges), x, y in zip(frames, r, s, strict=True))
    packed = Counter()
    for row in rows:
        partial = {(): 1}
        for (counts, _), label in zip(frames, row, strict=True):
            total, single, sign = counts[label]
            odd, rem = divmod(single - sign, 2)
            assert rem == 0 and 0 <= odd <= total
            partial = {prev + (role,): mass * n for prev, mass in partial.items()
                       for role, n in enumerate((total - odd, odd))}
        packed.update(partial)
    return {role: marked.unpack(n, sum(widths)) for role, n in packed.items() if n}


def main():
    doc = audit.read(anc / 'marks' / 'ingredients.json')
    witness = audit.read(Path(__file__).with_name('witness.json'))
    plan = audit.read(anc / 'matching' / 'inner-plan.json')
    for key in ('numerator', 'x', 'u'):
        plan[key] = witness[key]
    edits = audit.read(anc / 'matching' / 'slots.json')
    specs, physical = audit.check_policies(plan)
    occupancy, stats, books = marked.input_books(doc)
    aux = doc['auxiliary']
    frames = marked.systems(aux, occupancy, stats)
    sizes = audit.extras(plan, doc, frames)
    revised = audit.closed_books(doc, plan, frames, sizes, books, edits)
    grammar, touch = marked.expressions(doc, occupancy, revised)
    tables = audit.structure(doc, grammar, touch, plan, specs, edits)
    dims = set(physical.values())
    joint = audit.joint_sequences(doc, frames, {w for w in dims if len(w) > 1}, sizes)
    short = {w for w in dims if len(w) == 1 and w[0] <= 9}
    joint.update(audit.short_lists(doc, books, marked.unpack, short))
    for w in dims:
        if len(w) == 1 and w[0] > 9:
            k = w[0] - 9
            joint[w] = {(0,): {k: (367**k + 277**k)//2},
                        (1,): {k: (367**k - 277**k)//2}}

    def leaves(tree):
        return 1 if tree == 1 else leaves(tree[0]) + leaves(tree[1])

    for key, trees in witness['layouts'].items():
        w = tuple(map(int, key.split(',')))
        assert w in dims and all(w != tuple(item[1:]) for item in plan['closed'])
        entries = []
        for k, tree in zip(w, trees, strict=True):
            if k >= 19:
                assert tree is None
                entries.append(frames[k])
            else:
                assert leaves(tree) == k
                entries.append(reflected_table(tree, False, aux, frames[1]))
        rows = ['ZVAB' if x == 'NVAB' else x for x in aux['rowsets'][str(len(w))]]
        widths = tuple(sizes[k] for k in w)
        joint[w] = joint_words(rows, entries, widths)
    assert set(joint) == dims
    arrays = {w: joint[p] for w, p in physical.items()}
    print('request lists', len(arrays), 'classes', sum(map(len, arrays.values())), flush=True)
    audit.numbers(plan, tables, arrays, audit.read(totals), doc['scheme']['rows'])


if __name__ == '__main__':
    main()
