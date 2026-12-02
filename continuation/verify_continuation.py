"""Verify the new 700-coordinate witness and the sharp four-factor obstruction."""
from functools import cache
from itertools import combinations, product
import json
from math import prod
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / 'baseline/inan700'))
import verify as v

WIDTHS = (4, 5, 6, 7, 9)
DIGITS = 18


def read(name):
    return json.loads((HERE / name).read_text())


def load(old, new):
    labels = v.families()
    factors = list(map(frozenset, labels.values()))
    idx = dict(zip(v.LABELS, range(7)))
    previous = {
        k: tuple(map(tuple, v.expanded(k, factors, idx, old['edits'][str(k)]))) for k in WIDTHS
    }
    v.require(len(factors) == 14, 'inherited factor library')
    updated = {
        k: tuple(map(tuple, v.expanded(k, factors, idx, new['edits'][str(k)]))) for k in WIDTHS
    }
    v.require(len(factors) == 14, 'new witness uses the inherited factor library')
    targets = v.nb(labels['N']), v.nb(labels['A'] | labels['D'])
    return factors, previous, updated, targets


def value(factors, targets):
    stats = []
    for factor in factors:
        flags = [0] * 4
        for x in factor:
            y = v.sstar(x)
            flags[int(y in targets[0]) + 2 * int(y in targets[1])] += 1
        a, b, c, d = flags
        stats.append((a + b + c + d, b + c + d, b + c, b - c))

    @cache
    def row(w):
        j, a, b, c = (prod(stats[x][i] for x in w) for i in range(4))
        v.require((b-c)%2 == 0, 'parity')
        return j, j-a+(b-c)//2
    return row


def score(counts):
    return v.terminal(v.branches(counts, True))


def pair_metric(a, b):
    def hamming(x, y):
        return sum(i != j for i, j in zip(x, y))

    return min(hamming(a[0], b[0]) + hamming(a[1], b[1]),
               hamming(a[0], b[1]) + hamming(a[1], b[0]))


def strict_floor(m, digits=DIGITS):
    den = 10**digits
    lo, hi = 3*den, 4*den
    target = m * den**700
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**700 < target:
            lo = mid
        else:
            hi = mid
    v.require(lo**700 < target < hi**700, 'strict root interval')
    return lo


def two_rows(raw):
    return tuple(sorted(tuple(row) for row in raw))


def check_window(c, factors, baseline, counts, targets):
    active = set(baseline[5])
    prev = score(counts)
    for patch in c['preceding']:
        remove = set(map(tuple, patch['remove']))
        add = set(map(tuple, patch['add']))
        v.require(remove <= active and not active & add and len(remove)==len(add), 'preceding move address')
        active = active - remove | add
        pair = v.entire_code(sorted(active), factors, *targets)
        m = score({**counts,5:pair})
        v.require(m>prev, 'preceding score must increase')
        prev = m
    v.require(pair == tuple(c['prior_jq']), 'starting width-five counts')

    start, target, dip = (two_rows(c[key]) for key in ('start', 'target', 'dip'))
    v.require(set(start)<=active, 'initial two rows')
    fixed = sorted(active - set(start))
    fixed_j, fixed_q = v.entire_code(fixed, factors, *targets)
    v.require(len(fixed) == 164, 'number of fixed rectangles')
    nb = list(map(v.nb, factors))
    near = [[bool(n & f) for f in factors] for n in nb]
    pos = [[0] * len(factors) for _ in range(5)]
    for i, w in enumerate(fixed):
        for col, a in enumerate(w):
            pos[col][a] |= 1<<i
    masks = [[sum(b for hit, b in zip(near[a], col) if hit)
              for a in range(len(factors))] for col in pos]
    candidates = []
    for w in product(range(len(factors)), repeat=5):
        conflict = (1 << len(fixed))-1
        for col, a in enumerate(w):
            conflict &= masks[col][a]
        if not conflict:
            candidates.append(w)
    v.require(len(candidates) == c['rows'] == 55, 'all admissible rows')

    scores = {}
    pairs = {}
    mass = value(factors, targets)
    for a, b in combinations(candidates, 2):
        if all(near[x][y] for x, y in zip(a, b)):
            continue
        j1, q1 = mass(a)
        j2, q2 = mass(b)
        jq = fixed_j+j1+j2, fixed_q+q1+q2
        pairs[(a,b)] = jq
        scores[(a,b)] = score({**counts, 5:jq})
    v.require(len(scores) == c['states'] == 585, 'all legal unordered states')
    v.require([scores[s] for s in (start, dip, target)] ==
              [int(c['scores'][key]) for key in ('start', 'dip', 'target')], 'anchor terminal scores')
    v.require(scores[dip] < scores[start] < scores[target], 'strict ordering')
    above = [s for s, n in scores.items() if n > scores[dip]]
    alternate = two_rows(c['alternate'])
    v.require(set(above) == {start, alternate, target} and scores[start] < scores[alternate] < scores[target]
              and pair_metric(start, alternate) == 4 and pair_metric(start,target) == 4,
              'three-edit obstruction above the critical score')
    v.require(sum(m == scores[target] for m in scores.values()) == 1
              and max(scores.values()) == scores[target], 'unique target maximum')
    v.require((pair_metric(start,target), pair_metric(start,dip), pair_metric(dip,target))
              == (4,1,3), 'direct and lower-score realizing paths')
    v.require([tuple(y-x for x,y in zip(pair,pairs[s])) for s in (dip,target)] ==
              list(map(tuple,c['deltas'])) == [(0,-93440),(0,3827152)], 'anchor side-book deltas')
    print('width-five window',len(fixed),'fixed rows,',len(candidates),'candidates,',len(scores),'states')
    print('minimum nondecreasing batch: 4. Sharp cap-3 floor at unchanged j and q-q0 = -93440.')
    print('3 states above that floor, both alternatives at distance 4 from the starting state.')
    return fixed, (fixed_j, fixed_q)


def main():
    previous, current = read('previous-witness.json'), read('witness.json')
    factors, prior_rows, new_rows, targets = load(previous, current)
    old_counts, new_counts = {}, {}
    print('width rows replaced delta_size delta_outside')
    for k in WIDTHS:
        a, b = prior_rows[k], new_rows[k]
        j, q = old_counts[k] = v.entire_code(a, factors, *targets)
        J, Q = new_counts[k] = v.entire_code(b, factors, *targets)
        v.require(len(b) == len(a), 'side-book row count')
        v.require(j == J and Q >= q, 'fixed side-book size and outside improvement')
        for entry, counts in ((previous,old_counts[k]),(current,new_counts[k])):
            z = entry['edits'][str(k)]
            v.require(counts == (z['j'],z['q']), 'witness counts')
        print(k,len(b),len(set(a)-set(b)),J-j,Q-q)
    m, M = score(old_counts), score(new_counts)
    v.require(m == int(previous['M']) and M == int(current['M']) and M > m,
              'exact same-length comparison')
    for witness, counts in ((previous,old_counts),(current,new_counts)):
        v.require([list(p) for p in v.branches(counts, True)] == witness['profiles'], 'branch profiles')
    for label, num in [('previous', m),('current', M)]:
        root = strict_floor(num)
        print(label,'strict root interval:',format_root(root),format_root(root+1))
    print('Current cardinality:', M)
    check_window(read('four-window.json'),factors,prior_rows,old_counts,targets)


def format_root(z):
    den = 10**DIGITS
    return f'{z//den}.{z%den:0{DIGITS}d}'


if __name__ == '__main__':
    main()
