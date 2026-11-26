"""Exhaustively search ordinary Gao bracketings and the tied terminal configurations."""
import argparse
from functools import lru_cache
from itertools import product
import json
from pathlib import Path
from verify_bound import counts,score,check

@lru_cache(None)
def trees(indices):
    if len(indices)==1:
        return (indices[0],)
    out=[]
    # Include both orders. Indices retain their physical target coordinates.
    for mask in range(1,(1<<len(indices))-1):
        left=tuple(i for bit,i in enumerate(indices) if mask>>bit&1)
        right=tuple(i for i in indices if i not in left)
        out.extend(product(trees(left),trees(right)))
    return tuple(out)

def search(data,exhaustive):
    books=[]
    for n in data["nodes"]:
        factors=n["factors"]
        book=sorted({tuple(counts(data["tables"],factors,t)) for t in trees(tuple(range(len(factors))))})
        books.append(book)
    check([len(b) for b in books]==[9,2,1,30],"book counts")
    initial=[[tuple(n["book"][4:6]),tuple(n["book"][6:8])] for n in data["nodes"]]
    m=score(data,False,initial)
    while True:
        previous=m
        for i,node in enumerate(data["nodes"]):
            for k in (0,1):
                best=initial[i][k]
                for x in books[i]:
                    initial[i][k]=x
                    candidate=score(data,False,initial)
                    if candidate>m:
                        m,best=candidate,x
                initial[i][k]=best
        if m==previous:
            break
    check(m==int(data["cardinality"]),"discovery result")
    print("Distinct (j,q) counts",*(len(b) for b in books))
    print("Coordinate search reproduces the new cardinality.")
    if exhaustive:
        count=0;winners=0;best=0
        bookpairs=[list(product(b,repeat=2)) for b in books]
        for assignment in product(*bookpairs):
            value=score(data,False,assignment)
            count+=1
            if value>best:
                best,winners=value,1
            elif value==best:
                winners+=1
        print("Tied terminal slots:",count,"assignments;",winners,"maximizers; best =",best)
        check(count==291600 and best==m,"exhaustive check")

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--exhaustive",action="store_true")
    args=ap.parse_args()
    data=json.loads((Path(__file__).resolve().parent/"certificate.json").read_text())
    search(data,args.exhaustive)
