"""Reproduce the fixed train/test study with Python standard library only."""
import csv
import hashlib
from itertools import permutations, product
import json
from math import comb, sqrt
from statistics import mean
from selection import (HERE,NODES,ORIGINAL,CODES,dot,edits,encode,evaluate,
                       slot_gradient,value,wordsum)

def trees(split):
    orders = [''.join(x) for x in permutations('012')]
    if split=='development':
        return [('S3b','012','','K4a')]
    if split=='train':
        return product(('S3a','S3c','S3e'),orders,('',),('K3a','K4a'))
    return product(('S3d','S3f','S3g','S3h'),orders,('S2a','S2b'),('K4b',))

def case(tree):
    vectors,profiles = evaluate(ORIGINAL)
    base = encode(tree,vectors)
    code = CODES[tree[-1]]
    k = len(code[0])
    slots = [base]*k
    gradients = [slot_gradient(code,slots,p) for p in range(k)]
    gradient = list(map(sum,zip(*gradients)))
    m0 = value(code,base)
    rows = []
    for action,i,state in edits():
        vec,ps = evaluate(state)
        b = encode(tree,vec)
        delta = [y-x for y,x in zip(b,base)]
        for p,g in enumerate(gradients):
            # Finite perturbation at one occurrence is exactly linear.
            patched = slots.copy()
            patched[p] = b
            if wordsum(code,patched)-m0 != dot(g,delta):
                raise ValueError('One-occurrence identity failed')
        rows.append(dict(action=action, node=NODES[i], size_delta=ps[i][0]-profiles[i][0],
            aux=(ps[i][2]-profiles[i][2])/profiles[i][2], m=value(code,b),
            tangent=dot(gradient,delta), features=[x/sum(base) for x in delta]))
    if any(row['size_delta'] for row in rows):
        raise ValueError('Unexpected immediate main-code change')
    return m0,rows

def fit(train):
    rows=[(row['features'],(row['m']-m)/m) for m,rs in train for row in rs]
    scale=[sqrt(mean(a[i]**2 for a,_ in rows)) or 1 for i in range(7)]
    x=[([v/s for v,s in zip(a,scale)],y) for a,y in rows]
    mat=[[mean(a[i]*a[j] for a,y in x)+(0.001 if i==j else 0) for j in range(7)]
          +[mean(a[i]*y for a,y in x)] for i in range(7)]
    # Positive-definite ridge normal equations; reduce the augmented matrix.
    for i in range(7):
        mat[i]=[v/mat[i][i] for v in mat[i]]
        for j in range(7):
            if j!=i:
                c=mat[j][i]
                mat[j]=[v-c*w for v,w in zip(mat[j],mat[i])]
    return [mat[i][-1]/scale[i] for i in range(7)]

def metrics(tree,m,rows,w):
    n=len(rows)
    best=max(row['m'] for row in rows)
    g=sum(r['m']>m for r in rows)
    key='/'.join(tree)
    for row in rows:
        row['ridge']=dot(row['features'],w)
        row['tie']=hashlib.sha256((key+'|'+row['action']).encode()).hexdigest()
    out={}
    for name in ['aux','ridge','tangent']:
        ranked=sorted(rows,key=lambda x:(-x[name],x['tie']))
        first=next((i+1 for i,r in enumerate(ranked) if r['m']>m),None)
        out[name]=dict(best1=int(ranked[0]['m']==best),hit1=int(first==1),
            hit3=int(first is not None and first<=3),first=first,first_action=ranked[0]['action'])
    out['uniform']=dict(best1=sum(r['m']==best for r in rows)/n,hit1=g/n,
        hit3=1-comb(n-g,3)/comb(n,3) if n-g>=3 else 1.0,
        first=(n+1)/(g+1) if g else None)
    return dict(positive=g,methods=out)

def main():
    sets={split:[(t,*case(t)) for t in trees(split)] for split in ('train','test','development')}
    w=fit([(m,r) for _,m,r in sets['train']])
    report=dict(ridge=w,splits={})
    with (HERE/'cases.csv').open('w',newline='') as file:
        writer=csv.writer(file)
        writer.writerow(['split','tree','action','node','local_main_delta','aux_relative','ridge','tangent_exact','baseline_M','edited_M'])
        for split,cases in sets.items():
            result={}
            for t,m,rows in cases:
                tag='/'.join(t)
                result[tag]=metrics(t,m,rows,w)
                for r in rows:
                    writer.writerow([split,tag,r['action'],r['node'],r['size_delta'],r['aux'],r['ridge'],r['tangent'],m,r['m']])
            summary={}
            for method in ['uniform','aux','ridge','tangent']:
                summary[method]={}
                for attr in ('best1','hit1','hit3','first'):
                    vals=[q['methods'][method][attr] for q in result.values() if q['methods'][method][attr] is not None]
                    summary[method][attr]=mean(vals) if vals else None
            report['splits'][split]=dict(n=len(cases),solvable=sum(q['positive']>0 for q in result.values()),averages=summary,cases=result)
            print(split,len(cases),report['splits'][split]['solvable'],json.dumps(summary))
    (HERE/'benchmark.json').write_text(json.dumps(report,indent=2)+'\n')
if __name__=='__main__':
    main()
