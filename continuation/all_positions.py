"""Optimize every factor of one row with the other rectangles held fixed."""
import argparse
from collections import defaultdict
import json
from math import prod
from pathlib import Path

from verify_continuation import HERE, WIDTHS, load, read, score, v


def factors_by_size(factors):
    groups=defaultdict(list)
    for i,S in enumerate(factors):
        groups[len(S)].append(i)
    return groups


def weights(factors,targets):
    out=[]
    for S in factors:
        c=[0]*4
        for x in S:
            y=v.sstar(x)
            c[int(y in targets[0])+2*int(y in targets[1])]+=1
        v.require(c[0]==0,'all factor words hit at least one target class')
        out.append((c[1]+c[2],c[1]-c[2]))
    return out


def conflict_masks(rows,near):
    w=len(rows[0])
    group=[[0]*len(near) for _ in range(w)]
    for i,row in enumerate(rows):
        for col,a in enumerate(row):
            group[col][a] |= 1<<i
    return [[sum(mask for hit,mask in zip(near[a],col) if hit) for a in range(len(near))] for col in group]


def pass_once(rows, factors, near, targets):
    masks=conflict_masks(rows,near)
    active=(1<<len(rows))-1
    width=len(rows[0])
    groups=factors_by_size(factors)
    by_size=tuple(groups[len(S)] for S in factors)
    stat=weights(factors,targets)

    mass_by_choices={}
    for group in groups.values():
        a,b=zip(*(stat[i] for i in group))
        mass_by_choices[tuple(group)]=max(a),min(b),max(b)
    mandatory=[[active]*len(factors) for _ in range(width)]
    restrict=[[0]*len(factors) for _ in range(width)]
    for col in range(width):
        for a in range(len(factors)):
            for b in by_size[a]:
                mandatory[col][a] &= masks[col][b]
                restrict[col][a] |= masks[col][b]
            restrict[col][a]=restrict[col][a].bit_count()

    def outside(w):
        return (prod(stat[a][0] for a in w)-prod(stat[a][1] for a in w))//2

    proposals=[]
    for i,row in enumerate(rows):
        choices=[by_size[a] for a in row]
        order=sorted(range(width),key=lambda p:(restrict[p][row[p]],len(choices[p])))
        floor=outside(row)
        best=floor
        picked=None
        current=list(row)
        fixed_suffix=[active]*(width+1)
        max_single=[1]*(width+1)
        min_signed=[1]*(width+1)
        max_signed=[1]*(width+1)
        for d in range(width-1,-1,-1):
            col=order[d]
            fixed_suffix[d]=fixed_suffix[d+1] & mandatory[col][row[col]]
            a,b,c=mass_by_choices[tuple(choices[col])]
            max_single[d]=a*max_single[d+1]
            vals=(b*min_signed[d+1],b*max_signed[d+1],
                  c*min_signed[d+1],c*max_signed[d+1])
            min_signed[d],max_signed[d]=min(vals),max(vals)
        choices = [sorted(g,key=lambda a:(stat[a][0],-abs(stat[a][1]),-a),reverse=True)
                   for g in choices]

        def visit(d, hit, single, signed):
            nonlocal best,picked
            if hit & fixed_suffix[d]:
                return
            least_signed=signed*(min_signed[d] if signed>=0 else max_signed[d])
            if (single*max_single[d]-least_signed)//2 <= best:
                return
            if d==width:
                assert hit==0
                best=(single-signed)//2
                picked=tuple(current)
                return
            col=order[d]
            for a in choices[col]:
                current[col]=a
                f,g=stat[a]
                visit(d+1, hit & masks[col][a], single*f, signed*g)

        visit(0, active ^ (1<<i),1,1)
        if picked is not None:
            proposals.append((best-floor,i,picked))

    new=list(rows)
    applied=[]
    total_gain=0
    for gain,i,row in sorted(proposals,reverse=True):
        if all(any(not near[a][b] for a,b in zip(row,other)) for other in applied):
            new[i]=row
            applied.append(row)
            total_gain+=gain
    return tuple(new), len(proposals), len(applied), total_gain


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('width',type=int,choices=WIDTHS)
    parser.add_argument('--rounds',type=int,default=12)
    parser.add_argument('--witness',type=Path,default=HERE/'witness.json')
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    previous, current=read('previous-witness.json'),json.loads(args.witness.read_text())
    factors, _, books, targets=load(previous,current)
    near=[[bool(s & z) for z in map(v.nb,factors)] for s in factors]
    totals={int(k):(d['j'],d['q']) for k,d in current['edits'].items()}
    k=args.width
    initial=rows=books[k]
    j,q=totals[k]
    for epoch in range(args.rounds):
        new,n,m,gain=pass_once(rows,factors,near,targets)
        v.require(v.entire_code(new,factors,*targets)==(j,q+gain),'exact new geometry')
        print(k,'pass',epoch+1,'proposals',n,'accepted',m,'outside gain',gain,flush=True)
        if not gain:
            break
        q+=gain
        new_totals={**totals,k:(j,q)}
        v.require(score(new_totals)>score(totals),'terminal improvement')
        totals=new_totals
        rows=new
        args.output.write_text(json.dumps(dict(width=k,remove=sorted(set(initial)-set(rows)),
            add=sorted(set(rows)-set(initial)),jq=[j,q],M=str(score(totals))),indent=2)+'\n')

if __name__=='__main__':
    main()
