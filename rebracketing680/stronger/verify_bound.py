"""Recheck the rebracketed side-code witness. Standard library, Python 3.9+."""
import argparse
import hashlib
import importlib.util
import itertools
import json
import sys
from functools import lru_cache
from math import prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
LABELS = "BNADOHV"
PERP = dict(zip(LABELS, ("OHV", "ADOHV", "NDH", "NAV", "BN", "BNA", "BND")))
# Class order in ordinary Gao products: B,R,P^H,P^V,X^0,X^H,X^V.
BLOCKS = (
    ((0, 0), (2, 5), (3, 6), (5, 3), (6, 2)), ((1, 4), (4, 1)),
    ((2, 4), (4, 3)), ((3, 4), (4, 2)),
    ((4, 4), (5, 5), (5, 6), (6, 5), (6, 6)),
    ((5, 4), (4, 6)), ((6, 4), (4, 5)),
)

def check(ok, message):
    if not ok:
        raise ValueError(message)

def walk(tree, leaf, combine):
    if isinstance(tree, int):
        return leaf(tree)
    left, right = tree
    return combine(walk(left, leaf, combine), walk(right, leaf, combine))

def tensor(x, y):
    return [sum(x[a]*y[b] for a,b in blocks) for blocks in BLOCKS]

def counts(tables, factors, tree):
    """Evaluate the four parity-character weights on the Gao main code."""
    actual = walk(tree, lambda x: [x], lambda x,y:x+y)
    check(sorted(actual) == list(range(len(factors))), "source tree does not match target factors")
    def weight(flag, mode):
        a,b,c,d = flag
        return (a+b+c+d, b+c+d, b+c, b-c)[mode]
    def evaluate(mode):
        out = walk(tree, lambda i:[weight(row,mode) for row in tables[factors[i]]], tensor)
        return out[0]+out[1]
    j, nonempty, singleton, signed = map(evaluate, range(4))
    check((singleton-signed)%2 == 0, "odd-character integrality")
    return [j, j-nonempty+(singleton-signed)//2]

def swap(p):
    a,t,s,o,h,v=p
    return a,t,s,o,v,h

def het(l,r,book):
    a,t,s,o,h,v=l
    A,T,S,O,H,V=r
    j0,o0,h0,v0,jh,qh,jv,qv=book
    out=((a-t)*(A-T)+t*S+s*T, t*O+o*T, j0*O+jh*H+jv*V,
         o0*O+qh*H+qv*V, h0*O+(jv-qv)*V, v0*O+(jh-qh)*H)
    check(out[2]==sum(out[3:]), "bad profile partition")
    return out

def ordinary(l,r):
    a,t,s,o,h,v=l
    return het(l,r,[s,o,h,v,s,s-o,s,s-o])

def phi(p):
    a,t,s,o,h,v=p
    return dict(zip(LABELS,(a-t,o,v,h,t,t,t)))

def word_sum(words,vectors):
    return sum(prod(v[ch] for v,ch in zip(vectors,w)) for w in words)

def verify_word_rules(data):
    def sep(x,y):
        return any(b in PERP[a] for a,b in zip(x,y))
    rule,terminal=data["rule"],data["terminal"]
    for words,length in [(rule[c],3) for c in LABELS]+[(terminal,4)]:
        check(all(len(w)==length and all(k in LABELS for k in w) for w in words),"invalid word")
        check(all(sep(a,b) for a,b in itertools.combinations(words,2)),"unseparated words")
    for l in LABELS:
        for k in PERP[l]:
            check(all(sep(a,b) for a in rule[l] for b in rule[k]),"unseparated families")

def score(data,changed,overrides=None):
    n=data["nodes"]; base=data["base"]
    def g(i,p):
        b=n[i]["book"]
        if changed:
            b=b[:4]+2*n[i]["new_side"]
        if overrides is not None:
            h,v=overrides[i]
            b=b[:4]+list(h)+list(v)
        return het(n[i]["left"],p,b)
    g0=g(0,base); g1=g(1,base); g2=g(2,g1)
    g5=g(3,swap(ordinary(swap(base),base)))
    top=list(map(phi,[g0,g2,swap(g5)]))
    s3={ch:word_sum(words,top) for ch,words in data["rule"].items()}
    return word_sum(data["terminal"],[s3]*4)

def reference_tree(n):
    tree=0
    for i in range(1,n):
        tree=[tree,i]
    return tree

def verify(data):
    verify_word_rules(data)
    for node in data["nodes"]:
        f=node["factors"]
        original=counts(data["tables"],f,reference_tree(len(f)))
        check(2*original==node["book"][4:],"public side counts: "+node["name"])
        check(counts(data["tables"],f,node["source_tree"])==node["new_side"],"new side counts: "+node["name"])
        print(node["name"],*node["new_side"])
    left=[sum(15 if x=="15X" else int(x) for x in n["factors"]) for n in data["nodes"]]
    dimension=4*((left[0]+5)+(left[2]+left[1]+5)+(left[3]+10))
    check(dimension==data["dimension"]==680,"dimension")
    new,old=score(data,True),score(data,False)
    check(old==int(data["prior"]) and new==int(data["cardinality"]) and new>old,"integer comparison")
    for m,z in [(new,3258839229186336776),(old,3258839160955833304)]:
        check(z**680 < m*10**(18*680) < (z+1)**680,"root bracket")
    print("dimension",dimension,"\nM",new,"\nM minus Roehrig",new-old)
    print("3.258839229186336776 < new root < 3.258839229186336777")

def geometric_replay(data,tang,roehrig):
    sys.path.insert(0,str(tang.resolve()))
    source=roehrig/"scripts/c9_patterns.py"; cert=roehrig/"certificates/c9.json"
    for file,digest in [(tang/"check_c9.py","9591b7f2c53faef015a1043003ce3b48a270bea6d0bec2f42db57d60167349fb"),
        (source,"9b18e0501eeaf788168bc5f1edd16f8af246a1312264bf16ed7e1dd447f4f692"),(cert,"bbd4224dfca15519cbc2340a195c11295aa904719c643ced277738688abe0d67")]:
        check(hashlib.sha256(file.read_bytes()).hexdigest()==digest,"upstream digest: "+str(file))
    import check_c9 as ck
    from shannon.gadget import SideCodebook,sigma,gao,hetgao,Phi
    spec=importlib.util.spec_from_file_location("prior_count",source)
    prior=importlib.util.module_from_spec(spec);spec.loader.exec_module(prior)
    prior.base_tables=lru_cache(maxsize=1)(prior.base_tables)
    tables=prior.base_tables()
    check(data["tables"]=={k:tables[k] for k in data["tables"]},"derived leaf geometry")
    ledger=ck.C.load_certificates(recomputed=True); base=ck.C.base_profiles(ledger)[0]
    t2=ck.C.theorem2(ledger);patterns=ck.tan_patterns(ledger,t2)
    deposited=json.loads(cert.read_text());check(data["prior"]==deposited["M"],"published M")
    pcs=[s["pattern"] for s in deposited["gadgets"] if s["op"]=="hetgao"]
    check(pcs==[n["pattern"] for n in data["nodes"]],"input patterns")
    def target_types(name):
        inner,right=prior.factors(name)
        head=[prior.TYPES[name[2:-1].split(",")[0]]] if name.startswith("S<") else target_types(inner)
        return head+[prior.TYPES[right.lstrip("s")]]
    check([target_types(name) for name in pcs]==[n["factors"] for n in data["nodes"]],"target factor order")
    prior.extend_patterns(ck,t2,base,patterns,pcs)
    def g(i,r):
        node=data["nodes"][i];l,b,_=patterns[pcs[i]]
        n,h,v=b["J0"],b["JH"],b["JV"]
        check(list(l.as_tuple())==node["left"] and node["book"]==[n.j0,n.o0,n.h0,n.v0,h.j,h.q,v.j,v.q],"derived left library")
        t=walk(node["source_tree"],lambda k:tables[node["factors"][k]],prior.combine)
        j=sum(sum(row) for row in t[:2]);q=sum(row[0]+row[2] for row in t[:2])
        check([j,q]==node["new_side"],"four-state check")
        s=SideCodebook(j,q)
        return hetgao(l,r,J0=n,JH=s,JV=s)
    vec=[Phi(g(0,base)),Phi(g(2,g(1,base))),Phi(sigma(g(3,sigma(gao(sigma(base),base)))))]
    rule=ck.bpz.S3b; code=ck.bpz.K4a
    check(data["rule"]=={k:["".join(w) for w in ws] for k,ws in rule.items()} and data["terminal"]==["".join(w) for w in code],"BPZ words")
    top=ck.bpz.apply_rule(rule,vec)
    check(ck.bpz.apply_code(code,[top]*4)==int(data["cardinality"]),"geometric replay cardinality")
    print("Full geometric replay and four-state count passed.")

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--full",nargs=2,type=Path,metavar=("TANG","ROEHRIG"))
    args=ap.parse_args();dat=json.loads((HERE/"certificate.json").read_text())
    if args.full:
        check(__debug__,"run without -O for upstream checks");geometric_replay(dat,*args.full)
    verify(dat)
