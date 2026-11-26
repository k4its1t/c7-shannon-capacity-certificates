"""Replay the modified 680-coordinate certificate using the pinned upstream checker.

Usage: python3 -IB replay.py /path/to/c9-shannon-c7-lower-bound-certificate
Python 3.9+; standard library only. No network access by this script.
"""
import hashlib
import importlib.util
import json
from pathlib import Path
import sys

PIN = 'b5d6c2c2c981f89f5c62f3db9d26dab045464f81'
MANIFEST_SHA = '1075a446af99d8db5c072e25b41b62fad1f3efc1863e8ca6a92d423ab84b7eb5'
CHECKER_SHA = '9591b7f2c53faef015a1043003ce3b48a270bea6d0bec2f42db57d60167349fb'
BASELINE_SHA = '8d55f7465bdedf6b1ea9c4ad3504c1b68c93705500590ff11b6fca66cb9d1f2a'
HERE = Path(__file__).resolve().parent


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_file(path, expected):
    actual = hashlib.sha256(path.read_bytes()).hexdigest()
    require(actual == expected, f'SHA-256 mismatch for {path}')


def replay(repo):
    check_file(repo / 'check_c9.py', CHECKER_SHA)
    check_file(repo / 'certificate.json', BASELINE_SHA)
    check_file(repo / 'vendor_tan.sha256', MANIFEST_SHA)
    for line in (repo / 'vendor_tan.sha256').read_text().splitlines():
        digest, name = line.split(maxsplit=1)
        check_file(repo / 'vendor_tan' / name.strip(), digest)

    original = json.loads((repo / 'certificate.json').read_text())
    variant_path = HERE / 'certificate.json'
    variant = json.loads(variant_path.read_text())
    expected_steps = [dict(step) for step in original['gadgets']]
    g5, = (step for step in expected_steps if step['name'] == 'g5')
    require(g5 == dict(name='g5', op='hetgao', pattern='P10A', R='G5'), 'wrong baseline step')
    alias = 'P10A-both-plus'
    g5['pattern'] = alias
    require(variant['gadgets'] == expected_steps and variant['top'] == original['top'],
            'unexpected construction difference')

    # The original checker performs the live base and nested neighborhood counts.
    # Add one legal pattern name without altering any existing pattern.
    spec = importlib.util.spec_from_file_location('upstream_c9', repo / 'check_c9.py')
    ck = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(ck)
    original_patterns = ck.tan_patterns

    def patterns_with_variant(ledger, theorem2):
        patterns = original_patterns(ledger, theorem2)
        left, options, dimension = patterns['P10A']
        plus, auxiliary = options['JH'], options['JV']
        require((plus.j, plus.q, auxiliary.j, auxiliary.q) == (134753, 27488, 134689, 28980),
                'side-book parameters differ')
        patterns[alias] = (left, dict(options, JV=plus), dimension)
        return patterns

    ck.tan_patterns = patterns_with_variant
    sys.argv = [str(repo / 'check_c9.py'), str(variant_path)]
    require(ck.main() == 0, 'upstream replay failed')
    new, old = int(variant['M']), int(original['M'])
    require(variant['dimension'] == original['dimension'] == 680 and new > old,
            'strict same-dimension improvement failed')
    floor_15 = 3258838710861247
    require(floor_15**680 <= new * 10**(15*680) < (floor_15+1)**680, 'decimal enclosure failed')
    print('SAME-DIMENSION CHECK: M_new > M_original; decimal enclosure verified using integers.')
    print('M_new - M_original =', new - old)


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit(f'Usage: python3 -IB replay.py /path/to/upstream-checkout (commit {PIN})')
    replay(Path(sys.argv[1]).resolve())
