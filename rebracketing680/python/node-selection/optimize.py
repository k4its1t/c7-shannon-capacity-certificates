"""Exhaust the tied tree and bound the four independently editable terminal positions."""
from itertools import product
import json
from math import prod
from selection import (CODES, DATA, HERE, OPTIONS, ORIGINAL, decimal_floor, dot,
                       edits, encode, evaluate, slot_gradient, value, wordsum)
TREE=('S3b','012','','K4a')
CODE=CODES['K4a']

def box_prune(vectors,active,incumbent):
    """A single-position improvement proved uniformly over all surviving contexts."""
    bounds=[]
    for candidates in active:
        columns=list(zip(*(vectors[i] for i in candidates)))
        bounds.append(([min(c) for c in columns],[max(c) for c in columns]))
    kept=[]
    for pos,ids in enumerate(active):
        low=slot_gradient(CODE,[s[0] for s in bounds],pos)
        high=slot_gradient(CODE,[s[1] for s in bounds],pos)
        ref=vectors[incumbent[pos]]
        def can_match(i):
            delta=[a-b for a,b in zip(vectors[i],ref)]
            return sum(d*(h if d>0 else l) for d,l,h in zip(delta,low,high))>=0
        kept.append([i for i in ids if can_match(i)])
    return kept

def main():
    mapping={}
    state_count=0
    for state in product(*(range(len(opts)) for opts in OPTIONS)):
        state_count+=1
        b=encode(TREE,evaluate(state)[0])
        mapping.setdefault(b,state)
    vectors=list(mapping)
    states=list(mapping.values())
    scores=[value(CODE,b) for b in vectors]
    best=max(range(len(scores)),key=scores.__getitem__)
    base=encode(TREE,evaluate(ORIGINAL)[0])
    m0=value(CODE,base)
    if m0!=int(DATA['baseline']['M']):
        raise ArithmeticError('Pinned baseline was not reproduced')
    single=[(value(CODE,encode(TREE,evaluate(state)[0])),action,state) for action,_,state in edits()]
    single.sort(reverse=True)
    active=[list(range(len(vectors))) for _ in range(4)]
    chosen=[best]*4
    steps=[]
    while True:
        before=chosen.copy()
        for p in range(4):
            weights=slot_gradient(CODE,[vectors[j] for j in chosen],p)
            chosen[p]=max(active[p],key=lambda i:dot(weights,vectors[i]))
        steps.append(chosen.copy())
        if chosen==before:
            break
    lower=wordsum(CODE,[vectors[i] for i in chosen])
    history=[[len(v) for v in active]]
    while True:
        reduced=box_prune(vectors,active,chosen)
        sizes=[len(v) for v in reduced]
        if sizes==history[-1]:
            break
        history.append(sizes)
        active=reduced
    remaining=prod(len(v) for v in active)
    exact=remaining<=200000
    if exact:
        for ids in product(*active):
            score=wordsum(CODE,[vectors[i] for i in ids])
            if score>lower:
                lower,chosen=score,list(ids)
    out=dict(option_counts=list(map(len,OPTIONS)),assignment_count=state_count,
        distinct_subtrees=len(vectors),baseline_root=decimal_floor(m0,680),
        single_count=len(single),single_improving=sum(m>m0 for m,_,_ in single),
        best_single=dict(action=single[0][1],state=single[0][2],M=str(single[0][0]),root=decimal_floor(single[0][0],680)),
        tied_best=dict(state=states[best],M=str(scores[best]),root=decimal_floor(scores[best],680)),
        untied_best=dict(states=[states[i] for i in chosen],M=str(lower),root=decimal_floor(lower,680)),
        pruning_history=history,remaining=remaining,exact_by_initial_box=exact,
        best_response_sweeps=len(steps))
    (HERE/'optimization.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({k:out[k] for k in ('option_counts','assignment_count','distinct_subtrees','single_count','single_improving','pruning_history','remaining','exact_by_initial_box')}))
    for k in ('best_single','tied_best','untied_best'):
        print(k,out[k].get('state',out[k].get('states')),out[k]['root'])
if __name__=='__main__':
    main()
