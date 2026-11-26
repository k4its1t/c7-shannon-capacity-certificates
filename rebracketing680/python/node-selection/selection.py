"""Exact integer evaluation of the five editable definitions and the BPZ top."""
from functools import lru_cache
from itertools import product
import json
from math import prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = json.loads((HERE/'library.json').read_text())
LABELS = 'BNADOHV'
NODES = tuple(DATA['nodes'])
BASE = tuple(DATA['base'])

def choices(node):
    spec = DATA['nodes'][node]
    n0, nh, nv = spec['neutral'][0], *spec['sides'][:2]
    order = [(n0,nh,nv)] + list(product(spec['neutral'],spec['sides'],spec['sides']))
    return list(dict.fromkeys(tuple(tuple(v) for v in item) for item in order))

OPTIONS = [choices(node) for node in NODES]
ORIGINAL = (0,)*len(NODES)

def sigma(p):
    a,t,s,o,h,v = p
    return a,t,s,o,v,h

def phi(p):
    a,t,s,o,h,v = p
    return a-t,o,v,h,t,t,t

@lru_cache(None)
def gadget(i, choice, right):
    a,t,s,o,_,_ = DATA['nodes'][NODES[i]]['left']
    A,T,S,O,H,V = right
    (j0,o0,h0,v0),(jh,qh),(jv,qv) = OPTIONS[i][choice]
    return ((a-t)*(A-T)+t*S+s*T, t*O+o*T, j0*O+jh*H+jv*V,
            o0*O+qh*H+qv*V, h0*O+(jv-qv)*V, v0*O+(jh-qh)*H)

def evaluate(state):
    g0 = gadget(0,state[0],BASE)
    g1 = gadget(1,state[1],BASE)
    g3 = gadget(2,state[2],sigma(g1))
    g5 = gadget(3,state[3],BASE)
    g7 = gadget(4,state[4],sigma(g5))
    return (phi(g0),phi(sigma(g3)),phi(sigma(g7))), (g0,g1,g3,g5,g7)

def indexed(words):
    return tuple(tuple(LABELS.index(c) for c in w) for w in words)

RULES = {k:tuple(indexed(fam[label]) for label in LABELS) for k,fam in DATA['rules'].items()}
CODES = {k:indexed(words) for k,words in DATA['terminals'].items()}

def wordsum(words, vectors):
    return sum(prod(v[j] for v,j in zip(vectors,w)) for w in words)

@lru_cache(100000)
def branch(rule, vectors):
    return tuple(wordsum(words,vectors) for words in RULES[rule])

def encode(tree, vectors):
    rule, order, binary, terminal = tree
    b = branch(rule,tuple(vectors[int(i)] for i in order))
    if binary:
        b = branch(binary,(b,phi(BASE)))
    return b

def value(code, b):
    return wordsum(code,[b]*len(code[0]))

def slot_gradient(code, slots, pos):
    weights = [0]*7
    for word in code:
        weights[word[pos]] += prod(v[j] for i,(v,j) in enumerate(zip(slots,word)) if i!=pos)
    return weights

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def decimal_floor(m,d,places=18):
    goal = m*10**(d*places)
    lo,hi = 0,7*10**places
    while hi-lo>1:
        mid = (hi+lo)//2
        if mid**d<=goal:
            lo = mid
        else:
            hi = mid
    return f'{lo//10**places}.{lo%10**places:0{places}d}'

def edits():
    for i,opts in enumerate(OPTIONS):
        for option in range(1,len(opts)):
            m = list(ORIGINAL)
            m[i] = option
            yield NODES[i]+'-'+str(option),i,tuple(m)
