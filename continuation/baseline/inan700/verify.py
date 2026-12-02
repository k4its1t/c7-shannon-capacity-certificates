"""Exact certificate replay for the 700-coordinate C7 construction (Python 3.9+)."""

import json
from functools import lru_cache
from itertools import product
from math import prod
from pathlib import Path

DATA = Path(__file__).resolve().parent / "data"
LABELS = "BNADOHV"
S3 = {
    "B": "BBB BHA NAV NDH NVD ABH AHN AHD DBV DVN DVD HND HDN HDD VNA VAB VDA",
    "N": "BVD NNN NVA ANH ADH AHN DNV DDH DHN HVD",
    "A": "NBA NAN ABB AAV AHA",
    "D": "NBD NDN DBB DAV DHA",
    "O": "",
    "H": "NNH NHN HNN HVV",
    "V": "NNV NVN VNN VVV",
}
K4 = "BBBB BNVB BAHB BDVB BHNB BHDB BVAB NBBV NNVH NAVH NDHH NHNH NHAH NVDV ABBV ANHH AAVH ADHH AHAH AVNH AVDH DBBH DNVV DAVV DDHV DHNV DHAV DVDV HBBA HNVD HAHD HAVN HDHN HDVD HHNN HHND HHAN HHDD HVAD HVDN VBBN VBBD VNVN VNVA VAHA VDVA VHDA VVNA VVAA".split()
SSTAR = [[[0, 2, 4, 1, 3], [1, -1, 1, 1, -1]], [0, 2, 0, 0, 2]]
SPEC = json.loads((DATA / "construction.json").read_text())
BASE = json.loads((DATA / "base_c7.json").read_text())
CERT = json.loads((DATA / "witness.json").read_text())
REFERENCE = int((DATA / "inan-original.txt").read_text().split()[1])
DENOMINATOR = 10**18
ROOT_FLOOR = 3258840599986701525


def require(value, message):
    if not value:
        raise ValueError(message)


def decode(x):
    return tuple(x // 7**i % 7 for i in range(5))


def encode(w):
    return sum(x * 7**i for i, x in enumerate(w))


def mask(xs):
    return sum(1 << x for x in xs)


OFFSETS = list(product((0, 1, 6), repeat=5))


@lru_cache(None)
def neighbors(x):
    u = decode(x)
    return frozenset(encode(tuple((a + b) % 7 for a, b in zip(u, v))) for v in OFFSETS)


def nb(xs):
    return set().union(*(neighbors(x) for x in xs))


def sstar(x):
    a, b, c, d, e = decode(x)
    return encode((a, (2 - c) % 7, e, b, (2 - d) % 7))


def families():
    I, X, H, V = (set(BASE[k]) for k in ("I0", "X", "PH", "PV"))
    R = {r for r, q in BASE["private_pairs"]}
    h, v = nb(H), nb(V)
    require(not X & h & v, "base transversal conflict")
    return dict(zip(LABELS, (I - R, X - h - v, X & v, X & h, R, H, V)))


def expanded(k, families, atom_ids, spec):
    grid = [[atom_ids[c] for c in w] for w in SPEC["codes"][str(k)]]
    sets = [frozenset(xs) for xs in spec["sets"]]
    require(
        all(len(z) == len(raw) for z, raw in zip(sets, spec["sets"])), "duplicate base coordinate"
    )
    ids = {S: i for i, S in enumerate(families)}
    extra = []
    for S in sets:
        if S not in ids:
            ids[S] = len(families)
            families.append(S)
        extra.append(ids[S])
    seen = set()
    for row, pos, which in spec["edits"]:
        require(
            0 <= row < len(grid) and 0 <= pos < k and 0 <= which < len(extra), "bad edit address"
        )
        require((row, pos) not in seen, "duplicate edit")
        seen.add((row, pos))
        grid[row][pos] = extra[which]
    return grid


def entire_code(grid, sets, X0, X1):
    # A column mask contains all rectangles with a confusable coordinate factor.
    n = len(grid)
    k = len(grid[0])
    require(
        all(S and all(0 <= x < 7**5 and neighbors(x) & S == {x} for x in S) for S in sets),
        "dependent base factor",
    )
    conf = [[bool(nb_i & S) for S in sets] for nb_i in map(nb, sets)]
    positions = [[0] * len(sets) for _ in range(k)]
    require(all(len(w) == k for w in grid), "width")
    for i, w in enumerate(grid):
        for j, a in enumerate(w):
            positions[j][a] |= 1 << i
    conflict = [
        [sum(w for w, hit in zip(column, conf[a]) if hit) for a in range(len(sets))]
        for column in positions
    ]
    weights = []
    for S in sets:
        hist = [0] * 4
        for x in S:
            y = sstar(x)
            hist[int(y in X0) + 2 * int(y in X1)] += 1
        a, b, c, d = hist
        weights.append((a + b + c + d, b + c + d, b + c, b - c))
    j = q = 0
    for i, w in enumerate(grid):
        blocked = (1 << n) - 1
        for col, a in enumerate(w):
            blocked &= conflict[col][a]
        require(blocked == 1 << i, "rectangles not separated")
        size, nonempty, single, signed = (prod(weights[a][p] for a in w) for p in range(4))
        require((single - signed) % 2 == 0, "nonintegral parity count")
        j += size
        q += size - nonempty + (single - signed) // 2
    return j, q


def swap(p):
    return (*p[:4], p[5], p[4])


def het(l, r, n, h, v):
    a, t, s, o, _, _ = l
    A, T, S, O, H, V = r
    j0, o0, h0, v0 = n
    jh, qh = h
    jv, qv = v
    return (
        (a - t) * (A - T) + t * S + s * T,
        t * O + o * T,
        j0 * O + jh * H + jv * V,
        o0 * O + qh * H + qv * V,
        h0 * O + (jv - qv) * V,
        v0 * O + (jh - qh) * H,
    )


def gao(l, r):
    s, o, h, v = l[2:]
    return het(l, r, (s, o, h, v), (s, s - o), (s, s - o))


def lift(x):
    a, t, s, o, h, v = x
    return dict(zip(LABELS, (a - t, o, v, h, t, t, t)))


def wordsum(words, vs):
    return sum(prod(v[c] for c, v in zip(w, vs)) for w in words)


def terminal(profiles):
    vs = list(map(lift, profiles))
    branch = {key: wordsum(words.split(), vs) for key, words in S3.items()}
    return wordsum(K4, [branch] * 4)


def branches(side, change_neutral):
    base = (367, 8, 367, 322, 26, 19)
    g10 = gao(swap(base), base)
    g15 = gao(g10, base)
    jp = (134753, 27512)
    x10 = (134689, 28980)
    j15 = (49496015, 12843063)
    gads = {
        "G5": (base, 1),
        "sG5": (swap(base), 1),
        "sG10A": (swap(g10), 2),
        "sG15AX": (swap(g15), 3),
    }

    def output(name, improved):
        neutral = het(g10, base, g10[2:], jp, jp if improved else x10)[2:]

        def pattern(p):
            if p == "P15A8":
                return (g15, neutral, j15, j15), 3
            if p == "P10A":
                return (g10, g10[2:], jp, x10), 2
            require(p.startswith("N<") and p.endswith(">"), "unknown pattern")
            inner, c = p[2:-1].rsplit(",", 1)
            (Q, N, H, V), k = pattern(inner)
            C, d = gads[c]
            L = gao(Q, C)
            sib = het(Q, C, N, H, V)
            s = side[k + d]
            require(SPEC["patterns"][p]["k"] == k + d, "flat-code width")
            return (L, sib[2:], s, s), k + d

        def gadget(s):
            if s in gads:
                return gads[s]
            if s.startswith("s("):
                x, d = gadget(s[2:-1])
                return swap(x), d
            require(s.startswith("H[") and s.endswith(")"), "unknown gadget")
            p, r = s[2:-1].split("](", 1)
            (L, N, H, V), a = pattern(p)
            R, b = gadget(r)
            return het(L, R, N, H, V), a + b

        return gadget(name)

    results = [output(s, change_neutral and i == 0) for i, s in enumerate(SPEC["slots"])]
    require([d for _, d in results] == [8, 16, 11], "block lengths")
    return [p for p, d in results]


def verify():
    F = families()
    sets = list(map(frozenset, F.values()))
    ids = {s: i for i, s in enumerate(LABELS)}
    X0 = nb(F["N"])
    X1 = nb(F["A"] | F["D"])
    orig = {}
    changed = {}
    for pat in SPEC["patterns"].values():
        k = pat["k"]
        pair = (pat["j"], pat["q"])
        require(
            all(a == SSTAR for a in pat["auts"]) and len(pat["auts"]) == k, "automorphism mismatch"
        )
        require(k not in orig or orig[k] == pair, "inconsistent source book")
        orig[k] = pair
    for k, old in sorted(orig.items()):
        original = [[ids[a] for a in w] for w in SPEC["codes"][str(k)]]
        require(entire_code(original, sets, X0, X1) == old, "old book count")
        edits = CERT["edits"][str(k)]
        local = sets.copy()
        new = entire_code(expanded(k, local, ids, edits), local, X0, X1)
        require(new == (edits["j"], edits["q"]), "new book count")
        changed[k] = new
        print(f"width {k}: {len(original)} separated rectangles, (j,q) = {new}")
    require(terminal(branches(orig, False)) == REFERENCE, "Inan cardinality")
    ps = branches(changed, True)
    m = terminal(ps)
    require(
        [list(v) for v in ps] == CERT["profiles"] and m == int(CERT["M"]) > REFERENCE,
        "new cardinality",
    )
    require(ROOT_FLOOR**700 < m * DENOMINATOR**700 < (ROOT_FLOOR + 1) ** 700, "root interval")
    for floor, value in [
        (3258840587664197635, REFERENCE),
        (3258840593678286818, terminal(branches(orig, True))),
        (3258840593973292031, terminal(branches(changed, False))),
    ]:
        require(
            floor**700 < value * DENOMINATOR**700 < (floor + 1) ** 700, "ablation root interval"
        )
    print(
        "dimension = 700\nM =",
        m,
        "\nstrict enclosure: (3.258840599986701525, 3.258840599986701526)",
    )
    return m


if __name__ == "__main__":
    verify()
