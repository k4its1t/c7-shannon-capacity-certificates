"""Regenerate the rectangle-factor packing for the supplied 700-coordinate witness.
Python 3.10+; the verifier is separate. Use --output to persist a regenerated witness.
"""

from collections import Counter, defaultdict
from functools import lru_cache
from math import prod
from pathlib import Path
import argparse, itertools, json
from verify import SPEC, BASE, families, nb, mask, decode, encode, sstar, branches, terminal, CERT

here = Path(__file__).parent / "data"
F = families()
N = nb(F["N"])
Y = nb(F["A"] | F["D"])
A = BASE
S = SPEC
near = nb
dec = decode
enc = encode
transform = sstar
U = (1 << 16807) - 1
NBS = {l: nb(s) for l, s in F.items()}
act = {z: {v for v, ss in F.items() if ss.isdisjoint(NBS[z])} for z in F}
cover = {z: mask(s) for z, s in NBS.items()}


@lru_cache(None)
def maybe(req):
    allowed = U
    for ch in req:
        allowed &= ~cover[ch]
    return allowed


def wt(z):
    hist = Counter(int(transform(x) in N) + 2 * int(transform(x) in Y) for x in F[z])
    a, b, c, d = [hist[t] for t in range(4)]
    return (a + b + c + d, b + c + d, b + c, b - c)


weights = {z: wt(z) for z in F}


def constraints(words):
    k = len(words[0])
    cols = [{a: sum(1 << i for i, w in enumerate(words) if w[j] == a) for a in F} for j in range(k)]
    compat = [{a: sum(ds[b] for b in F if b not in act[a]) for a in F} for ds in cols]
    out = defaultdict(list)
    for ix, w in enumerate(words):
        qs = [ds[l] for ds, l in zip(compat, w)]
        prefix = [(1 << len(words)) - 1]
        for x in qs:
            prefix.append(prefix[-1] & x)
        suf = prefix[0]
        for j in range(k - 1, -1, -1):
            others = (prefix[j] & suf) & ~(1 << ix)
            req = "".join(z for z in F if cols[j][z] & others)
            out[w[j], req].append((ix, j))
            suf &= qs[j]
    return out


def stratum(x):
    y = transform(x)
    return int(y in N) + 2 * int(y in Y)


def ws(flag):
    return (1, int(flag != 0), int(flag == 1 or flag == 2), int(flag == 1) - int(flag == 2))


@lru_cache(None)
def move_candidates(label, req):
    B = F[label]
    forbidden = set().union(*(NBS[z] for z in req))
    blocks = defaultdict(list)
    for x in B:
        for y in near([x]):
            if y not in forbidden:
                blocks[y].append(x)
    moves = defaultdict(list)
    for y, tu in blocks.items():
        if len(tu) == 1 and y != tu[0] and y not in B:
            moves[tu[0]].append(y)
    opts = {}
    for x, yy in moves.items():
        ys = {}
        for y in yy:
            ys.setdefault(stratum(y), y)
        for a, v in ys.items():
            if a != stratum(x):
                opts.setdefault((tuple(i - j for i, j in zip(ws(a), ws(stratum(x))))), (x, [v]))
        for y, z in itertools.combinations(yy, 2):
            if all((a - b) % 7 in [0, 1, 6] for a, b in zip(dec(y), dec(z))):
                continue
            d = tuple(i + j - k for i, j, k in zip(ws(stratum(y)), ws(stratum(z)), ws(stratum(x))))
            opts.setdefault(d, (x, [y, z]))
    return opts


def ds(dim, delta):
    b = [a * b for a, b in zip(dim, delta)]
    return b[0], b[0] - b[1] + (b[2] - b[3]) // 2


def unpack(mask):
    while mask:
        x = mask & -mask
        yield x.bit_length() - 1
        mask -= x


def geometry(label, req):
    allowed = list(unpack(maybe(req)))
    n = len(allowed)
    adj = [0] * n
    for j, x in enumerate(allowed):
        for i, y in enumerate(allowed[:j]):
            if near_pair(x, y):
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return allowed, adj


@lru_cache(None)
def near_pair(x, y):
    return all((a - b) % 7 in (0, 1, 6) for a, b in zip(dec(x), dec(y)))


def solve(vertices, adj, weights):
    @lru_cache(None)
    def opt(s):
        if not s:
            return (0, 0)
        # factorize disconnected subgraphs
        comp = s & -s
        front = comp
        while front:
            nxt = 0
            for j in unpack(front):
                nxt |= adj[j]
            front = (nxt & s) & ~comp
            comp |= front
        if comp != s:
            a, x = opt(comp)
            b, y = opt(s ^ comp)
            return a + b, x | y
        j = max(unpack(s), key=lambda i: (s & adj[i]).bit_count())
        z = 1 << j
        a, x = opt((s ^ z) & ~adj[j])
        a += weights[j]
        b, y = opt(s ^ z)
        return (a, x | z) if a > b else (b, y)

    return [vertices[i] for i in unpack(opt((1 << len(adj)) - 1)[1])]


@lru_cache(None)
def vectors(l, req):
    C = {}

    def add(Z):
        v = tuple(sum(ws(stratum(x))[i] for x in Z) for i in range(4))
        C.setdefault(v, sorted(Z))

    add(F[l])
    if maybe(req).bit_count() <= 100:
        U, adj = geometry(l, req)
        # Auxiliary tie weights choose different optimal sets, diversity from all orders of flags.
        for order in itertools.permutations(range(4)):
            add(solve(U, adj, [10000 + order[stratum(x)] for x in U]))
    else:
        for _, (x, ys) in move_candidates(l, req).items():
            add(F[l] - {x} | set(ys))
        tf = here / "torus-picks.json"
        if tf.exists():
            for spec in json.loads(tf.read_text()):
                if (spec["label"], spec["req"]) == (l, req):
                    perm = spec["perm"]
                    sg = spec["sign"]
                    s = spec["shift"]
                    forbid = set().union(*(NBS[z] for z in req))
                    T = {
                        enc([(w[i] * sign + a) % 7 for i, sign, a in zip(perm, sg, s)])
                        for z in A[spec["seed"]]
                        for w in [dec(z)]
                    } - forbid
                    assert len(T) == spec["size"]
                    add(T)
    return C


def specific_sets(l, req):
    B = F[l]
    U = maybe(req)
    nb = {x: near([x]) for x in B}
    hits = defaultdict(list)
    for x, v in nb.items():
        for y in v:
            if y not in B:
                hits[y].append(x)
    by = defaultdict(list)
    for y, vs in hits.items():
        if len(vs) == 1 and (U >> y) & 1:
            by[vs[0]].append(y)
    # Baseline-preserving exchanges and a few deterministic packing objectives.
    moves = []
    for x, ys in by.items():
        for y in ys:
            moves.append((x, (y,)))
        for y, z in itertools.combinations(ys, 2):
            if not near_pair(y, z):
                moves.append((x, (y, z)))
    res = {}
    for order in [
        (0, 1, 2, 3),
        (3, 1, 2, 0),
        (1, 0, 3, 2),
        (2, 1, 0, 3),
        (3, 0, 2, 1),
        (2, 3, 1, 0),
    ]:

        def gain(ed):
            x, ys = ed
            return (len(ys) - 1, sum(order[stratum(y)] for y in ys) - order[stratum(x)])

        occupied = set()
        removed = set()
        for x, ys in sorted(moves, key=gain, reverse=True):
            if (
                gain((x, ys)) <= (0, 0)
                or x in removed
                or any(near_pair(y, z) for z in occupied for y in ys)
            ):
                continue
            occupied.update(ys)
            removed.add(x)
        Z = sorted((B - removed) | occupied)
        res[tuple(Z)] = Z
    return res.values()


@lru_cache(None)
def vecplus(l, req):
    c = vectors(l, req).copy()
    if maybe(req).bit_count() > 100:
        for Z in specific_sets(l, req):
            v = tuple(sum(ws(stratum(x))[i] for x in Z) for i in range(4))
            c.setdefault(v, Z)
    return c


class Geo:
    def __init__(self, W, km):
        self.k = km
        self.words = W
        self.n = len(W)
        self.sets = []
        self.norm = {}
        self.bit = []
        self.nb = []
        self.wts = []
        for a in F:
            self.new(F[a])
        self.initial = {a: self.norm[tuple(sorted(Z))] for a, Z in F.items()}
        self.letters = [[self.initial[a] for a in w] for w in W]

    def new(self, S):
        s = tuple(sorted(S))
        if s not in self.norm:
            self.norm[s] = len(self.sets)
            self.sets.append(s)
            self.bit.append(mask(s))
            self.nb.append(mask(near(s)))
            self.wts.append(tuple(sum(ws(stratum(x))[i] for x in s) for i in range(4)))
        return self.norm[s]

    def prep(self):
        self.apart = [
            [not (self.bit[i] & self.nb[j]) for j in range(len(self.sets))]
            for i in range(len(self.sets))
        ]
        pos = [defaultdict(int) for i in range(self.k)]
        for ix, w in enumerate(self.letters):
            for j, a in enumerate(w):
                pos[j][a] |= 1 << ix
        self.hits = [
            [
                sum(mask for b, mask in a.items() if not self.apart[x][b])
                for x in range(len(self.sets))
            ]
            for a in pos
        ]

    def valid(self, ix, w):
        ans = (1 << self.n) - 1
        for j, a in enumerate(w):
            ans &= self.hits[j][a]
        return ans == 1 << ix

    def change(self, ix, j, a, b):
        for z, ab in enumerate(self.apart):
            if ab[a] != ab[b]:
                self.hits[j][z] ^= 1 << ix
        self.letters[ix][j] = b

    def val(self, w):
        x, y, z, t = [prod(self.wts[a][j] for a in w) for j in range(4)]
        return x, x - y + (z - t) // 2


def solve_k(k, W, wj, wq):
    g = Geo(W, k)
    pool = []
    cons = constraints(W)
    for (l, req), jobs in cons.items():
        opt = vecplus(l, req)
        orig = weights[l]
        alts = [(v, g.new(Z)) for v, Z in opt.items() if v != orig]
        for ix, i in jobs:
            word = W[ix]
            sh = tuple(prod(weights[z][m] for z in word[:i] + word[i + 1 :]) for m in range(4))
            o = ds(sh, orig)
            for v, b in alts:
                n = ds(sh, v)
                gain = wj * (n[0] - o[0]) + wq * (n[1] - o[1])
                if gain > 0:
                    pool.append((gain, ix, i, b))
    g.prep()
    nchange = 0
    for gain, ix, i, b in sorted(pool, reverse=True):
        w = g.letters[ix]
        a = w[i]
        if a == b:
            continue
        nw = w.copy()
        nw[i] = b
        n = g.val(nw)
        o = g.val(w)
        if wj * (n[0] - o[0]) + wq * (n[1] - o[1]) > 0 and g.valid(ix, nw):
            g.change(ix, i, a, b)
            nchange += 1
    for ix, w in enumerate(g.letters):
        assert g.valid(ix, w)
    edits = []
    sets = {}
    C = [0, 0]
    for ix, (word, w) in enumerate(zip(W, g.letters)):
        val = g.val(w)
        C = [a + b for a, b in zip(C, val)]
        for j, (l, b) in enumerate(zip(word, w)):
            if g.initial[l] != b:
                if b not in sets:
                    sets[b] = len(sets)
                edits.append((ix, j, sets[b]))
    return dict(j=C[0], q=C[1], sets=[g.sets[b] for b in sets], edits=edits)


def score_q(qs):
    return terminal(branches(qs, True))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--output", type=Path)
    args = ap.parse_args()
    counts = {sp["k"]: (sp["j"], sp["q"]) for sp in SPEC["patterns"].values()}
    result = {}
    for k in sorted(counts):
        a, b = counts[k]
        m = score_q(counts)
        wj = score_q({**counts, k: (a + 1, b)}) - m
        wq = score_q({**counts, k: (a, b + 1)}) - m
        found = solve_k(k, SPEC["codes"][str(k)], wj, wq)
        counts[k] = found["j"], found["q"]
        result[str(k)] = found
        print(k, len(found["edits"]), counts[k], flush=True)
    m = score_q(counts)
    output = dict(M=str(m), edits=result, profiles=branches(counts, True))
    if args.output:
        args.output.write_text(json.dumps(output, separators=(",", ":")))
    if m != int(CERT["M"]):
        raise ArithmeticError("Search did not recover the certificate value")
    print("Regenerated the certified 360-digit integer.")


if __name__ == "__main__":
    main()
