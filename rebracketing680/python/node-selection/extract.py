"""Export legally certified choices and published BPZ word lists from pinned sources."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
CHECKER = '9591b7f2c53faef015a1043003ce3b48a270bea6d0bec2f42db57d60167349fb'
MANIFEST = '1075a446af99d8db5c072e25b41b62fad1f3efc1863e8ca6a92d423ab84b7eb5'
BASELINE = '8d55f7465bdedf6b1ea9c4ad3504c1b68c93705500590ff11b6fca66cb9d1f2a'

def check(path, digest):
    if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
        raise ValueError(f'Unexpected upstream file {path}')

def extract(repo):
    check(repo/'check_c9.py', CHECKER)
    check(repo/'certificate.json', BASELINE)
    check(repo/'vendor_tan.sha256', MANIFEST)
    for line in (repo/'vendor_tan.sha256').read_text().splitlines():
        digest, name = line.split(maxsplit=1)
        check(repo/'vendor_tan'/name.strip(), digest)
    sys.path.insert(0, str(repo))
    import check_c9 as ck
    from shannon.gadget import neutral_from, own_auxiliary
    from shannon import bpz
    ledger = ck.C.load_certificates(recomputed=True)
    chain = ck.C.theorem2(ledger)
    patterns = ck.tan_patterns(ledger, chain)
    baseline = json.loads((repo/'certificate.json').read_text())
    nodes = {}
    for st in baseline['gadgets']:
        if st['op'] != 'hetgao':
            continue
        pat = st['pattern']
        if pat not in patterns:
            ck.chain_pattern(ledger, chain, patterns, pat)
        left, books, dim = patterns[pat]
        own, side = neutral_from(left), own_auxiliary(left)
        def neutral(j):
            return (j.j0,j.o0,j.h0,j.v0)
        def sides(j):
            return (j.j,j.q)
        nodes[st['name']] = dict(left=left.as_tuple(), dimension=dim, pattern=pat,
            neutral=[neutral(books['J0']),neutral(own)], sides=[sides(books['JH']),sides(books['JV']),sides(side)])
    if any(bpz.rule_problems(x) for x in bpz.RULES.values()) or any(bpz.code_problems(x) for x in bpz.CODES.values()):
        raise ValueError('Invalid BPZ word lists')
    return dict(nodes=nodes,base=ck.C.base_profiles(ledger)[0].as_tuple(),baseline=baseline,
        rules={k:{label:[''.join(w) for w in fam] for label,fam in rule.items()} for k,rule in bpz.RULES.items()},
        terminals={k:[''.join(w) for w in words] for k,words in bpz.CODES.items()})

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('upstream',type=Path)
    ap.add_argument('output',type=Path)
    args=ap.parse_args()
    args.output.write_text(json.dumps(extract(args.upstream.resolve()),indent=2)+'\n')
