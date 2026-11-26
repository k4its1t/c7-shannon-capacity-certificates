"""Exact elimination in the 2^56 four-slot library. Standard-library Python 3.9+."""
from collections import Counter
from itertools import product
import json
from math import prod
from optimize import CODE,TREE
from selection import HERE,OPTIONS,encode,evaluate,value,wordsum

COORDS=(0,1,2,3,5)
SLOPES=(-310,-500,326)
BOX_SCALE=10**7
WEIGHT_SCALE=10**10

def corners(pool):
    """Enclose b/b_B in a rational parallelotope, using the integer numerator form."""
    lower=[None]*4
    upper=[None]*4
    for b,n,a,d,h in pool:
        nums=(1000*n,1000*a-SLOPES[0]*n,1000*d-SLOPES[1]*n,1000*h-SLOPES[2]*n)
        den=1000*b
        for j,num in enumerate(nums):
            lo=num*BOX_SCALE//den
            hi=-((-num*BOX_SCALE)//den)
            lower[j]=lo if lower[j] is None else min(lower[j],lo)
            upper[j]=hi if upper[j] is None else max(upper[j],hi)
    result=[]
    for x,*residual in product(*zip(lower,upper)):
        point=(1000*BOX_SCALE,1000*x,*(1000*r+s*x for r,s in zip(residual,SLOPES)))
        if min(point)<=0:
            raise ArithmeticError('Certificate requires positive corners')
        result.append(point)
    return result

def effective_terms():
    index={0:0,1:1,2:2,3:3,5:4,6:4}
    return Counter(tuple(index[j] for j in w) for w in CODE if 4 not in w)

def weight_enclosure(pos,points,terms):
    others=[j for j in range(4) if j!=pos]
    terms=[(w[pos],*(w[i] for i in others),count) for w,count in terms.items()]
    vecs=set()
    for u,v,z in product(points,repeat=3):
        w=[0]*5
        for l,i,j,k,c in terms:
            w[l]+=c*u[i]*v[j]*z[k]
        if w[0]<=0:
            raise ArithmeticError('Normalization requires positive B weight')
        # w/w[0] lies between floor/S and (floor+1)/S coordinatewise.
        vecs.add(tuple(WEIGHT_SCALE*x//w[0] for x in w))
    return sorted(vecs)

def partition(rows):
    cols=list(zip(*rows))
    low=tuple(min(c) for c in cols)
    high=tuple(max(c)+1 for c in cols)
    if len(rows)<=6:
        return (low,high,None,rows)
    axis=max(range(1,5),key=lambda j:high[j]-low[j])
    rows.sort(key=lambda w:w[axis])
    mid=len(rows)//2
    return (low,high,(partition(rows[:mid]),partition(rows[mid:])),None)

def upper(delta,low,high):
    return sum((h if d>0 else l)*d for d,l,h in zip(delta,low,high))

def could_match(delta,tree):
    low,high,children,rows=tree
    if upper(delta,low,high)<0:
        return False
    if children is not None:
        return any(could_match(delta,child) for child in children)
    return any(upper(delta,w,tuple(i+1 for i in w))>=0 for w in rows)

def main():
    states=list(product(*(range(len(o)) for o in OPTIONS)))
    full=[encode(TREE,evaluate(state)[0]) for state in states]
    if any(b[4]!=0 or b[5]!=b[6] or min(b[i] for i in COORDS)<=0 for b in full):
        raise ValueError('Five-coordinate reduction failed')
    if len(set(full))!=len(states) or len(states)!=16384:
        raise ArithmeticError('Unexpected number of distinct subtrees')
    short=(0,0,0,1,0)
    winner=states.index(short)
    reduced=[tuple(b[i] for i in COORDS) for b in full]
    ref=reduced[winner]
    points=corners(reduced)
    terms=effective_terms()
    kept=[]
    for p in range(4):
        bounds=partition(weight_enclosure(p,points,terms))
        ids=[i for i,b in enumerate(reduced) if could_match(tuple(x-y for x,y in zip(b,ref)),bounds)]
        if winner not in ids:
            raise ArithmeticError('The incumbent must survive')
        kept.append(ids)
        print('slot',p,'survivors',len(ids),flush=True)
    if prod(len(ids) for ids in kept)>1000000:
        raise ArithmeticError('Final enumeration too large')
    optimum=-1
    count=0
    for ids in product(*kept):
        size=wordsum(CODE,[full[i] for i in ids])
        if size>optimum:
            optimum,count,solution=size,1,ids
        elif size==optimum:
            count+=1
    if count!=1 or any(states[i]!=short for i in solution):
        raise ArithmeticError('Uniqueness check failed')
    known=json.loads((HERE/'optimization.json').read_text())
    if str(optimum)!=known['untied_best']['M'] or optimum!=value(CODE,full[winner]):
        raise ArithmeticError('Unexpected optimum. Inspect explicit witness.')
    report=dict(choices_per_slot=len(states),full_space=len(states)**4,
                survivors_by_slot=[[states[i] for i in ids] for ids in kept],
                final_enumerations=prod(map(len,kept)),maximizers=count,states=[states[i] for i in solution],
                M=str(optimum),root_floor_18=known['untied_best']['root'])
    (HERE/'global-certificate.json').write_text(json.dumps(report,indent=2)+'\n')
    print('Exact global maximizers:',count,'of',report['full_space'],'assignments')
if __name__=='__main__':
    main()
