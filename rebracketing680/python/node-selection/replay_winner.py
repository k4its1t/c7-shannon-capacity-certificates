"""Rebuild the best untied code with the original checker and five-dimensional geometry."""
import argparse
from copy import deepcopy
from itertools import product
import json
from pathlib import Path
import sys
from extract import check, MANIFEST, BASELINE, CHECKER

HERE=Path(__file__).resolve().parent

def expand(original, result):
    states=result['untied_best']['states']
    proof=deepcopy(original)
    proof.update(M=result['untied_best']['M'], gadgets=[])
    proof.pop('previous_best',None)
    proof['top'].pop('rule_inputs')
    proof['top']['subtrees']=[]
    editable=[step['name'] for step in original['gadgets'] if step['op']=='hetgao']
    for pos,state in enumerate(states):
        newname={step['name']:f"s{pos}_{step['name']}" for step in original['gadgets']}
        for step in original['gadgets']:
            item=step.copy()
            for key in ('name','of','L','R'):
                if key in item:
                    item[key]=newname.get(item[key],item[key])
            if step['op']=='hetgao':
                choice=state[editable.index(step['name'])]
                item['pattern']=f"choice_{step['name']}_{choice}"
            proof['gadgets'].append(item)
        proof['top']['subtrees'].append(['Phi('+newname[word[4:-1]]+')' for word in original['top']['rule_inputs']])
    return proof

def run(repo):
    check(repo/'check_c9.py',CHECKER)
    check(repo/'certificate.json',BASELINE)
    check(repo/'vendor_tan.sha256',MANIFEST)
    for line in (repo/'vendor_tan.sha256').read_text().splitlines():
        digest,name=line.split(maxsplit=1)
        check(repo/'vendor_tan'/name.strip(),digest)
    sys.path.insert(0,str(repo))
    import check_c9 as ck
    from shannon.gadget import neutral_from,own_auxiliary
    original=json.loads((repo/'certificate.json').read_text())
    result=json.loads((HERE/'optimization.json').read_text())
    cert=expand(original,result)
    path=HERE/'winner-certificate.json'
    if path.exists() and json.loads(path.read_text())!=cert:
        raise ValueError('Witness is inconsistent with optimization.json')
    path.write_text(json.dumps(cert,indent=2)+'\n')
    old=ck.tan_patterns
    def augmented(ledger,t2):
        pats=old(ledger,t2)
        for st in original['gadgets']:
            if st['op']!='hetgao':
                continue
            p=st['pattern']
            if p not in pats:
                ck.chain_pattern(ledger,t2,pats,p)
            left,books,dim=pats[p]
            own=own_auxiliary(left)
            neutral=[books['J0'],neutral_from(left)]
            side=[books['JH'],books['JV'],own]
            seen=set()
            initial=(neutral[0],side[0],side[1])
            for n,h,v in [initial]+list(product(neutral,side,side)):
                key=(n.j0,n.o0,n.h0,n.v0,h.j,h.q,v.j,v.q)
                if key in seen:
                    continue
                alias=f"choice_{st['name']}_{len(seen)}"
                seen.add(key)
                pats[alias]=left,dict(J0=n,JH=h,JV=v),dim
        return pats
    ck.tan_patterns=augmented
    sys.argv=[str(repo/'check_c9.py'),str(path)]
    if ck.main()!=0:
        raise ArithmeticError('Upstream checker failed')
    m,d=int(cert['M']),cert['dimension']
    digits=int(result['untied_best']['root'].replace('.',''))
    if not digits**d <= m*10**(18*d) < (digits+1)**d:
        raise ArithmeticError('Decimal interval failed')
    if m<int(original['M']) or m<int(result['best_single']['M']):
        raise ArithmeticError('Unexpected comparison')
    print('Custom witness and 18-decimal enclosure checked using upstream arithmetic.')
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('upstream',type=Path)
    run(ap.parse_args().upstream.resolve())
