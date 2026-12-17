"""Separation and exact role profiles for ordered binary trees."""
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb


def normalized_rules(aux):
    flip = aux['flip']
    rules = {label: tuple(a + flip[b] for a, b in terms)
             for label, terms in aux['binary'].items()}
    mirror = {**flip, '*': '*'}
    for label, terms in rules.items():
        assert sorted(mirror[a] + mirror[b] for a, b in terms) == sorted(rules[flip[label]])
    return rules


def certify_edges(edges, rules):
    def separated(first, second):
        return any(pair in edges for pair in zip(first, second, strict=True))
    for terms in rules.values():
        assert all(separated(a, b) for a, b in combinations(terms, 2))
    derived = {(a, b) for a in rules for b in rules
               if all(separated(x, y) for x in rules[a] for y in rules[b])}
    assert derived == edges
    return derived


def leaf_table(seed, labels):
    # A state contains total counts indexed by free groups, followed by the
    # two counts with a unique parity. A free group prevents a unique parity.
    table = []
    for label in labels:
        empty, even, odd, both = seed[label]
        assert not empty and all(set(v) <= {1} for v in (even, odd, both))
        table.append(((sum(v.get(1, 0) for v in (even, odd, both)),),
                      even.get(1, 0), odd.get(1, 0)))
    return tuple(table)


def merge(left, right, left_width, instructions):
    free = ((0,) * left_width + (1,), 0, 0)
    left = left + (free,)
    table = []
    for terms in instructions:
        counts = Counter()
        even = odd = 0
        for a, b in terms:
            poly_a, even_a, odd_a = left[a]
            poly_b, even_b, odd_b = right[b]
            for i, n in enumerate(poly_a):
                for j, m in enumerate(poly_b):
                    counts[i + j] += n * m
            even += even_a * even_b + odd_a * odd_b
            odd += even_a * odd_b + odd_a * even_b
        table.append((tuple(counts[i] for i in range(max(counts) + 1)), even, odd))
    return tuple(table)


def library(seed, rules):
    labels = sorted(rules)
    index = {s: i for i, s in enumerate(labels + ['*'])}
    joins = [[(index[a], index[b]) for a, b in rules[s]] for s in labels]
    leaf = leaf_table(seed, labels)

    @cache
    def enumerate_width(width):
        if width == 1:
            return {leaf: 1}
        states = Counter()
        for cut in range(1, width):
            for left, n in enumerate_width(cut).items():
                for right, m in enumerate_width(width - cut).items():
                    states[merge(left, right, cut, joins)] += n * m
        assert sum(states.values()) == comb(2 * width - 2, width - 1) // width
        return states

    def evaluate(tree):
        if tree == 1:
            return 1, leaf
        a, b = tree
        n, left = evaluate(a)
        m, right = evaluate(b)
        return n + m, merge(left, right, n, joins)
    return labels, enumerate_width, evaluate


def primary_frames(seed, rules, layouts):
    labels, _, evaluate = library(seed, rules)
    result = {}
    for layout, trees in layouts.items():
        entries = {}
        for i, (k, tree) in enumerate(zip(layout, trees, strict=True)):
            width, values = evaluate(tree)
            assert width == k
            bins = {}
            for label, (poly, even, odd) in zip(labels, values, strict=True):
                dual = {k - f: n for f, n in enumerate(poly) if n}
                dual[k] -= even + odd
                assert min(dual.values()) >= 0
                bins[label] = ({}, {k: even} if even else {}, {k: odd} if odd else {},
                               {d: n for d, n in dual.items() if n})
            entries[i] = bins
        result[layout] = entries
    return result


def original(width):
    if width == 1:
        return 1
    if width >= 8:
        return [original(6), original(width-6)]
    return [original(width-1), 1]


def certify_menus(frames, words):
    common = set.intersection(*(edges for edges, _ in frames.values()))
    assert len(common) == 42
    for rows in words.values():
        for x, y in combinations(rows, 2):
            assert any(pair in common for pair in zip(x, y, strict=True))
