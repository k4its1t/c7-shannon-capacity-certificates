"""Exact search for size or outside-count improvements to Inan's J+ at radius two."""
from collections import defaultdict
from itertools import combinations, product

import numpy as np

from verify_continuation import HERE, v

N = 7**5
BLOCK = 256
COMPONENTS = ('BB', 'HD', 'VA', 'DV', 'AH', 'ON', 'NO')
DIGITS = np.array([v.decode(u) for u in range(N)], dtype=np.int16)
OFFSETS = np.array(list(product((-1, 0, 1), repeat=5)), dtype=np.int16)
NEIGHBORS = (((DIGITS[:,None,:] + OFFSETS[None,:,:]) % 7)
             @ np.array([7**i for i in range(5)])).astype(np.int16)


def transform(code):
    x0,x1,x2,x3,x4 = v.decode(code)
    return v.encode(((2-x1)%7,x3,x0,(2-x2)%7,x4))


def read_book(families):
    atoms = {a: np.array(sorted(transform(x) for x in atom)) for a, atom in families.items()}
    edits = {'-':set(), '+':set()}
    for line in (HERE / 'upstream/c7/exchanges.txt').read_text().splitlines():
        fields = line.partition('#')[0].split()
        if fields:
            sign,x,y = fields
            edits[sign].add((int(x),int(y)))
    base = {(int(x),int(y)) for a,b in COMPONENTS for x in atoms[a] for y in atoms[b]}
    assert len(base) == 134753 and edits['-'] <= base and not base & edits['+']
    old = sorted(base - edits['-'] | edits['+'])
    assert len(old) == 134753 and len(edits['-']) == len(edits['+']) == 272
    return atoms, edits, old


def is_separate(a,b):
    return any(x not in v.neighbors(y) for x,y in zip(a,b))


def scan(families, atoms, edits, book):
    even, odd = [np.isin(np.arange(N), sorted(v.nb(group)))
                 for group in (families['N'], families['A'] | families['D'])]

    def outside(x,y):
        return int(not ((even[x] and even[y]) or (odd[x] and odd[y])))

    q = sum(outside(*w) for w in book)
    assert q == 27512
    slices = defaultdict(list)
    for x,y in book:
        slices[x].append(y)
    slices = {x:np.array(ys, dtype=np.int16) for x,ys in slices.items()}
    corrections = defaultdict(list)
    for sign,delta in (('-',-1),('+',1)):
        for x,y in sorted(edits[sign]):
            for u in NEIGHBORS[x]:
                corrections[int(u)].append((y,delta))

    covers = {a:np.bincount(NEIGHBORS[A].ravel(),minlength=N).astype(np.int16)
              for a,A in atoms.items()}
    left,right = (np.stack([covers[xy[i]] for xy in COMPONENTS]) for i in (0,1))
    single, double = defaultdict(list), defaultdict(list)
    uncovered = 0
    for a in range(0,N,BLOCK):
        b=min(N,a+BLOCK)
        # A confusable five-coordinate box contains at most 2^5 members of
        # an independent set. Seven terms and 544 corrections fit in int16.
        coverage = left[:,a:b].T @ right
        for x in range(a,b):
            counts = coverage[x-a]
            for y,delta in corrections.get(x,()):
                counts[NEIGHBORS[y]] += delta
            assert counts.min() >= 0
            keep = slices.get(x)
            uncovered += int((counts==0).sum())
            few = (counts>=1) & (counts<=2)
            if keep is not None:
                assert (counts[keep]==1).all()
                few[keep] = False
            candidates = np.flatnonzero(few)
            if not len(candidates):
                continue
            rows = [int(z) for z in NEIGHBORS[x] if z in slices]
            labels = [(z,int(y)) for z in rows for y in slices[z]]
            ylabels = np.array([y for _,y in labels])
            for start in range(0,len(candidates),BLOCK):
                ys = candidates[start:start+BLOCK]
                hit = np.ones((len(ys),len(labels)),dtype=bool)
                for k in range(5):
                    delta = (DIGITS[ys,k,None] - DIGITS[ylabels,k][None,:]) % 7
                    hit &= (delta<=1) | (delta==6)
                assert (hit.sum(axis=1)==counts[ys]).all()
                for y,H in zip(ys,hit):
                    block = tuple(sorted(labels[i] for i in np.flatnonzero(H)))
                    outsider = x,int(y)
                    if len(block)==1:
                        single[block[0]].append(outsider)
                    else:
                        assert len(block)==2
                        double[block].append(outsider)

    assert uncovered == 0
    assert sum(map(len,single.values())) == 5134
    assert sum(map(len,double.values())) == 144347
    assert len(double) == 135808
    for old,others in single.items():
        assert all(outside(*w)<=outside(*old) for w in others)
        assert not any(is_separate(x,y) for x,y in combinations(others,2))

    # Any improving move with two deletions must contain a word that hits
    # both deletions. Otherwise it decomposes into singleton neighborhoods.
    for (a,b),pool in double.items():
        limit = outside(*a) + outside(*b)
        local = pool + single.get(a,[]) + single.get(b,[])
        for x in pool:
            other=[]
            for y in local:
                if is_separate(x,y):
                    assert outside(*x)+outside(*y)<=limit
                    other.append(y)
            assert not any(is_separate(y,z) for y,z in combinations(other,2))
    print('j =',len(book),'q =',q)
    print(f'Enumerated {N*N} words. Outsiders with 0, 1 and 2 blockers: '
          f'{uncovered}, {sum(map(len,single.values()))}, {sum(map(len,double.values()))}.')
    print('No lexicographic improvement in (j, q) after deleting at most two words.')


def main():
    families=v.families()
    atoms,edits,book=read_book(families)
    scan(families,atoms,edits,book)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run Python with assertions enabled')
    main()
