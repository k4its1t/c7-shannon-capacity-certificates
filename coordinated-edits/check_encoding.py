"""Finite cross-checks of the geometric realization, minimum batch formula, and reduction."""

from functools import lru_cache
from itertools import combinations, permutations, product


def near(x, y):
    return (x - y) % 7 in (0, 1, 6)


def make_rows(d, clauses):
    bits = (len(clauses) - 1).bit_length() if clauses else 0
    rows = []
    for j, (old, new) in enumerate(clauses):
        row = [2 if old >> p & 1 else 0 if new >> p & 1 else 1 for p in range(d)]
        row.extend(1 if j >> p & 1 else 6 for p in range(bits))
        rows.append(tuple(row))
    return rows, bits


def legal_states(d, clauses):
    rows, bits = make_rows(d, clauses)
    assert all(
        any(not near(x, y) for x, y in zip(a, b)) for a, b in combinations(rows, 2)
    )
    states = set()
    for s in range(1 << d):
        point = [2 * ((s >> p) & 1) for p in range(d)] + [0] * bits
        legal = all(any(not near(x, y) for x, y in zip(point, row)) for row in rows)
        assert legal == all((o & ~s) or (n & s) for o, n in clauses)
        if legal:
            states.add(s)
    return states


def minimum_batch(d, states):
    costs = {0: 0}
    for s in sorted(states - {0}):
        costs[s] = min(
            max(c, bin(s ^ p).count("1")) for p, c in costs.items() if p & s == p
        )
    return costs[(1 << d) - 1]


@lru_cache(None)
def largest_component(d, arcs):
    reach = [
        [i == j or bool(arcs >> (d * i + j) & 1) for j in range(d)] for i in range(d)
    ]
    for k, i, j in product(range(d), repeat=3):
        reach[i][j] |= reach[i][k] and reach[k][j]
    return max(sum(reach[i][j] and reach[j][i] for j in range(d)) for i in range(d))


def graph_minimum(d, clauses):
    relations = {0}
    for old, new in clauses:
        arcs = [
            1 << (d * n + o)
            for o in range(d)
            if old >> o & 1
            for n in range(d)
            if new >> n & 1
        ]
        relations = {r | a for r in relations for a in arcs}
    return min(largest_component(d, r) for r in relations)


def main():
    d = 3
    clauses = [(x, y) for x, y in product(range(1, 1 << d), repeat=2) if not x & y]
    for s in range(1 << len(clauses)):
        cnf = [c for i, c in enumerate(clauses) if s >> i & 1]
        assert minimum_batch(d, legal_states(d, cnf)) == graph_minimum(d, cnf)
    print("All 4096 mixed-clause systems on three editable coordinates passed.")
    for d in range(2, 11):
        cyc = [(1 << p, 1 << ((p + 1) % d)) for p in range(d)]
        assert legal_states(d, cyc) == {0, (1 << d) - 1}
    print("Cyclic constructions checked directly in C7 for widths 2 through 10.")
    d = 4
    triples = [
        (a, b, c)
        for a, c in combinations(range(d), 2)
        for b in range(d)
        if b not in (a, c)
    ]
    # Precompute clause violations on the Boolean cube and order satisfaction independently.
    prefixes = list(permutations(range(d)))
    allowed = []
    for a, b, c in triples:
        pair = (1 << a) | (1 << c)
        allowed.append(legal_states(d, [(1 << b, pair), (pair, 1 << b)]))
    valid_orders = [
        sum(
            1 << i
            for i, (a, b, c) in enumerate(triples)
            if min(p.index(a), p.index(c)) < p.index(b) < max(p.index(a), p.index(c))
        )
        for p in prefixes
    ]
    for s in range(1 << len(triples)):
        states = set(range(1 << d))
        for i, ok in enumerate(allowed):
            if s >> i & 1:
                states &= ok
        assert (minimum_batch(d, states) == 1) == any(s & v == s for v in valid_orders)
    print("All 4096 Betweenness instances on four elements passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable certificate checks")
    main()
