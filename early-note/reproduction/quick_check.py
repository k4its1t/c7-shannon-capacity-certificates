"""Independent integer arithmetic for the four side-book choices, using exported intermediate counts.

Run without arguments with Python 3.9+. The full geometric replay is replay.py.
"""
import itertools
import json
from math import prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
LABELS = 'BNADOHV'
PERP = dict(B='OHV', N='ADOHV', A='NDH', D='NAV', O='BN', H='BNA', V='BND')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def separated(x, y):
    return any(b in PERP[a] for a, b in zip(x, y))


def verify_rules(rule, terminal):
    require(set(rule) == set(LABELS), 'label mismatch')
    for k, words in rule.items():
        for w in words:
            require(len(w) == 3 and set(w) <= set(LABELS), 'invalid rule word')
        require(all(separated(x, y) for x, y in itertools.combinations(words, 2)), 'intra-family rule')
        for other in PERP[k]:
            require(all(separated(x, y) for x in words for y in rule[other]), 'inter-family rule')
    require(all(len(w) == 4 and set(w) <= set(LABELS) for w in terminal), 'invalid terminal word')
    require(all(separated(x, y) for x, y in itertools.combinations(terminal, 2)), 'terminal independence')


def product(left, right, neutral, side_h, side_v):
    """Tandon, Thm 1, Eqs. 38–39. Each side is (size, count outside the neutral neighborhood)."""
    a, t, s, o, _, _ = left
    A, T, S, O, H, V = right
    j0, o0, h0, v0 = neutral
    jh, qh = side_h
    jv, qv = side_v
    result = ((a-t)*(A-T) + t*S + s*T, t*O + o*T,
              j0*O + jh*H + jv*V, o0*O + qh*H + qv*V,
              h0*O + (jv-qv)*V, v0*O + (jh-qh)*H)
    require(result[2] == sum(result[3:]), 'auxiliary partition')
    return result


def sigma(p):
    a, t, s, o, h, v = p
    return a, t, s, o, v, h


def phi(p):
    a, t, _, o, h, v = p
    return [a-t, o, v, h, t, t, t]


def apply_words(words, vectors):
    return sum(prod(v[c] for v, c in zip(vectors, w)) for w in words)


def root_floor(m, places):
    target = m * 10**(680*places)
    lo, hi = 0, 7 * 10**places
    while hi-lo > 1:
        mid = (hi+lo)//2
        if mid**680 <= target:
            lo = mid
        else:
            hi = mid
    return f'{lo // 10**places}.{lo % 10**places:0{places}d}'


def main():
    data = json.loads((HERE / 'arithmetic_inputs.json').read_text())
    certificate = json.loads((HERE / 'certificate.json').read_text())
    require(''.join(data['label_order']) == LABELS, 'incorrect label order')
    rule, terminal = data['S3b'], data['K4a']
    verify_rules(rule, terminal)
    five = (367, 8, 367, 322, 26, 19)
    ten = (134753, 5152, 134689, 105709, 12236, 16744)
    neutral = ten[2:]
    choices = {'X10': (134689, 28980), 'J+': (134753, 27488)}
    counts = {}
    for h, v in itertools.product(choices, repeat=2):
        inner = product(ten, five, neutral, choices[h], choices[v])
        outer = product(data['left45'], sigma(inner), data['neutral45'],
                        data['side45'], data['side45'])
        vectors = [dict(zip(LABELS, p)) for p in data['fixed_top_inputs'] + [phi(sigma(outer))]]
        branch = {k: apply_words(words, vectors) for k, words in rule.items()}
        m = apply_words(terminal, [branch]*4)
        counts[h, v] = m
        print(h, v, root_floor(m, 18))
    old, new = counts['J+', 'X10'], counts['J+', 'J+']
    require(old == int(data['baseline_M']), 'baseline cardinality mismatch')
    require(new == int(certificate['M']) and certificate['dimension'] == 4*(35+75+60),
            'variant cardinality or dimension mismatch')
    require(new > old and new == max(counts.values()), 'comparison failed')
    print('Exact cardinalities and 680th-root decimal enclosures verified.')


if __name__ == '__main__':
    main()
