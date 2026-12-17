"""Certify a global maximum of the fixed-multiplier total over all trees."""
from collections import Counter
from functools import cache
from itertools import product
from math import prod

import trees

SCALE = 10**24
RATIO = 10**12
GAP = 10**11
LOSS = 16 * (1 + 2 * 2**3)


def role_tables(seed, rules, numerator, den):
    labels, classes, evaluate = trees.library(seed, rules)
    # y = (numerator / den)^5. Scale both roles at each label by SCALE.
    a, b = numerator**5, den**5

    @cache
    def tables(k, p, q, divisor):
        weights = [a**i * b**(k-i) for i in range(k+1)]
        result = []
        for state in classes(k):
            entries = []
            for poly, _, odd in state:
                total = sum(n * weights[i] for i, n in enumerate(poly))
                score = total * p + odd * weights[0] * (q - p)
                assert score >= 0
                entries.append(SCALE * score // (divisor * weights[k]))
            result.append(tuple(entries))
        return tuple(result)

    def target(k, tree):
        width, state = evaluate(tree)
        assert width == k
        return list(classes(k)).index(state)

    return labels, classes, tables, target


def envelope(columns, rows, upper):
    # Columns are sets of possible tables. The rowwise extrema need not
    # be attained by a common tree, so this works on arbitrary subsets.
    choose = max if upper else min
    bounds = [tuple(choose(values) + int(upper) for values in zip(*col)) for col in columns]
    return sum(prod(bounds[i][x] for i, x in enumerate(row)) for row in rows)


def certify(columns, target, rows):
    """Exclude every non-target tuple by integer bounds on disjoint boxes."""
    scale = SCALE**len(columns)
    goal = envelope([(col[t],) for col, t in zip(columns, target, strict=True)], rows, False)
    covered = 0
    visits = 0
    stack = [tuple(tuple(range(len(col))) for col in columns)]
    while stack:
        box = stack.pop()
        visits += 1
        if all(len(ids) == 1 for ids in box) and tuple(ids[0] for ids in box) == target:
            continue
        bounds = [tuple(columns[i][j] for j in ids) for i, ids in enumerate(box)]
        top = envelope(bounds, rows, True)
        if (goal - top) * GAP > scale:
            covered += prod(map(len, box))
            continue
        i = max(range(len(box)), key=lambda j: len(box[j]))
        assert len(box[i]) > 1, ('failed to separate', box, target, (goal-top)*GAP//scale)
        # Split by median on a label of maximal range in this column.
        spread = [max(v) - min(v) for v in zip(*bounds[i])]
        x = spread.index(max(spread))
        ids = sorted(box[i], key=lambda j: columns[i][j][x])
        middle = len(ids)//2
        for part in (ids[:middle], ids[middle:]):
            stack.append(box[:i] + (tuple(part),) + box[i+1:])
    assert covered + 1 == prod(map(len, columns))
    return visits


def private_column(frame, labels, numerator, den):
    # A fixed private position has one weight, with no role or price factor.
    top = numerator**5
    bottom = den**5
    values = []
    for x in labels:
        empty, poly, odd, both = frame[1][x]
        assert not (empty or odd or both)
        k = max(poly)
        mass = sum(n * bottom**i * top**(k-i) for i, n in poly.items())
        values.append(SCALE * mass // top**k)
    return (tuple(values),)


def polynomial(blocks, offers, multipliers, wt, scale):
    """Absorb offers and multipliers into block coefficients."""
    result = []
    for block in blocks:
        coeff = Counter()
        for (supply, asks), poly in block.items():
            weight = wt(poly) * scale**(2-len(supply)-len(asks))
            for chosen in product(*(offers[tag] for tag in supply)):
                sig = tuple(t for t, _ in chosen)
                mult = multipliers[sig] if multipliers is not None else 1
                coeff[asks] += mult * weight * prod(n for _, n in chosen)
        result.append(coeff)
    return result


def evaluate(poly, demand):
    grad = Counter()
    total = 0
    for asks, coeff in poly.items():
        total += coeff * prod(demand[t] for t in asks)
        for z, tag in enumerate(asks):
            grad[tag] += coeff * prod(demand[t] for t in asks[:z] + asks[z+1:])
    return total, grad


def objective(blocks, demand):
    total = 0
    grad = Counter()
    for left, right in blocks:
        a, da = evaluate(left, demand)
        b, db = evaluate(right, demand)
        total += a*b
        for tag, v in da.items():
            grad[tag] += v*b
        for tag, v in db.items():
            grad[tag] += a*v
    return total, grad


def verify(left, right, joint, plan, multipliers, frames, rules, layouts, words, totals):
    import flow
    import bilateral as bi
    wt = flow.valuation(plan['numerator'], 70)
    labels, classes, tables, target = role_tables(frames[1][1], rules, plan['numerator'], flow.DEN)
    rows = {n: [tuple(labels.index(x) for x in row) for row in rs] for n, rs in words.items()}
    price = dict(zip(bi.TYPES, plan['x'], strict=True))
    assert all(0 < x < 2*flow.DEN for x in price.values())
    fixed = {k: private_column(v, labels, plan['numerator'], flow.DEN)
             for k, v in frames.items() if k >= 19}
    bounds = [Counter(), Counter()]
    actions = []
    for g, options in enumerate(plan['policies']):
        for n, j, *seq in options:
            if j < 0:
                continue
            w = bi.physical(tuple(seq), True)
            if len(w) == 1:
                for roles, poly in joint[w].items():
                    for bound in bounds:
                        bound[g, roles[0]] += n * wt(poly) // flow.PROB
                continue
            columns = []
            for k, c in zip(w, seq, strict=True):
                if k >= 19:
                    columns.append(fixed[k])
                else:
                    columns.append(tables(k, price[c, 0], price[c, 1], flow.DEN))
            actions.append((g, n, j, w, columns))
            for a in (0, 1):
                columns[j] = tables(w[j], 1-a, a, 1)
                for hi, bound in enumerate(bounds):
                    score = envelope(columns, rows[len(w)], hi)
                    d = n * flow.G * score // (flow.PROB * SCALE**len(w))
                    bound[g, a] += d if hi else max(0, d - LOSS)

    offers, requests = bi.sum_orders(plan, joint, wt)
    lhs = polynomial(left, offers, multipliers, wt, flow.G)
    rhs = polynomial(right, offers, None, wt, flow.G)
    blocks = [(lhs[i], rhs[j]) for i, j in bi.LINKS]
    demand = Counter({tag: vec[0] for tag, vec in requests.items()})
    assert bounds[0] <= demand <= bounds[1]
    assert objective(blocks, demand)[0] == totals['total']
    low, high = [objective(blocks, b)[1] for b in bounds]
    visits = 0
    costs = Counter()
    for g, n, j, w, columns in actions:
        assert low[g, 0] > 0 and low[g, 1] > 0
        lower = RATIO * low[g, 1] // high[g, 0]
        upper = RATIO * high[g, 1] // low[g, 0] + 1
        assert n * flow.G * RATIO > LOSS * (RATIO + upper) * flow.PROB * GAP
        # Integer lower bound on the improvement from replacing this occurrence.
        costs[w] += low[g, 0] * (n * flow.G * RATIO - LOSS * (RATIO + upper) * flow.PROB * GAP)
        for endpoint in (lower, upper):
            columns[j] = tables(w[j], RATIO, endpoint, RATIO)
            indices = tuple(target(k, t) if k <= 9 else 0
                            for k, t in zip(w, layouts[w], strict=True))
            try:
                visits += certify(columns, indices, rows[len(w)])
            except AssertionError as err:
                raise AssertionError((g, w, lower, upper)) from err
    assert {action[3] for action in actions} == set(layouts)
    widths = [k for w in layouts for k in w if k <= 9]
    counts = [prod(sum(classes(k).values()) for k in w if k <= 9) for w in layouts]
    sizes = [prod(len(classes(k)) for k in w if k <= 9) for w in layouts]
    first, _, last = layouts[9, 5, 9]
    assert target(9, first) != target(9, last)
    ties = prod(classes(k)[list(classes(k))[target(k, t)]]
                for w, shapes in layouts.items() for k, t in zip(w, shapes, strict=True) if k <= 9)
    assert visits == 11536 and sum(counts) == 39976482 and sum(sizes) == 912657
    assert len(widths) == 89 and 5*10**134 < prod(counts) < 6*10**134
    assert ties == 2048 and len(actions) == 57 and len(layouts) == 46
    denominator = flow.PROB * GAP * RATIO * totals['total']
    assert costs[9, 5, 9] * SCALE // denominator == 66294520361
    assert min(costs.values()) * SCALE // denominator == 313520779
    print('relative deficit floors at 10^24', min(costs.values()) * SCALE // denominator,
          'uniform', costs[9, 5, 9] * SCALE // denominator, 'maximizing assignments', ties)
    print('state counts', [len(classes(k)) for k in range(1, 10)])
    print('tree optimum', len(actions), 'actions', 2*len(actions), 'endpoint tests', visits, 'boxes')
    print('layouts', len(layouts), 'active positions', len(widths), 'shape sum', sum(counts),
          'state sum', sum(sizes), 'shape product', prod(counts), flush=True)
