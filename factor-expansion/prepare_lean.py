"""Regenerate the Lean input from a verified geometric witness."""

import argparse
from pathlib import Path

from expand_factors import HERE, WIDTHS, v
from verify_continuation import strict_floor
from verify_expansion import check


def nat_list(values):
    return '(readN "' + ','.join(map(str, values)) + '")'


def nat_chunks(values):
    return '(' + ' ++\n    '.join(nat_list(values[i:i + 700])
                                   for i in range(0, len(values), 700)) + ')'


def lean_pairs(values):
    return '[' + ', '.join(f'({a},{b})' for a, b in values) + ']'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--witness', type=Path, default=HERE / 'witness.json')
    parser.add_argument('--output', type=Path, default=HERE / 'lean/BookData.lean')
    args = parser.parse_args()
    factors, books, prior, current, prior_m, m = check(args.witness)
    bits = (len(factors) - 1).bit_length()
    book_codes = [nat_chunks([sum(a << (i * bits) for i, a in enumerate(row)) for row in books[k]])
                  for k in WIDTHS]
    ids = dict(zip(v.LABELS, range(len(v.LABELS))))
    original = {z['k']: (z['j'], z['q']) for z in v.SPEC['patterns'].values()}
    out = [
        'import Lean',
        'namespace Inan700',
        'def readN (s : String) : List Nat := (s.splitOn ",").map String.toNat!',
        'def atoms : Array (List Nat) := #[' + ',\n'.join(nat_list(sorted(s)) for s in factors) + ']',
        'def atomBits : Nat := ' + str(bits),
        'def widths : List Nat := ' + str(list(WIDTHS)),
        'def codes : List (List Nat) := [' + ',\n'.join(book_codes) + ']',
        'def pairs : List (Nat × Nat) := ' + lean_pairs(current[k] for k in WIDTHS),
        'def previousPairs : List (Nat × Nat) := ' + lean_pairs(prior[k] for k in WIDTHS),
        'def oldPairs : List (Nat × Nat) := ' + lean_pairs(original[k] for k in WIDTHS),
        'def seedI := ' + nat_list(v.BASE['I0']),
        'def seedX := ' + nat_list(v.BASE['X']),
        'def ph := ' + nat_list(v.BASE['PH']),
        'def pv := ' + nat_list(v.BASE['PV']),
        'def privatePairs : List (Nat × Nat) := ' + lean_pairs(v.BASE['private_pairs']),
        'def pubM : Nat := ' + str(v.REFERENCE),
        'def previousM : Nat := ' + str(prior_m),
        'def newM : Nat := ' + str(m),
        'def lowerEndpoint : Nat := ' + str(strict_floor(m)),
        'def topRule : List (List (List Nat)) := ' +
            str([[[ids[a] for a in w] for w in v.S3[c].split()] for c in v.LABELS]),
        'def topCode : List (List Nat) := ' + str([[ids[a] for a in w] for w in v.K4]),
        'end Inan700',
    ]
    args.output.write_text('\n'.join(out) + '\n')


if __name__ == '__main__':
    main()
