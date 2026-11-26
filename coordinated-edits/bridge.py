"""Recompute the structural threshold certificate from the frozen 700-coordinate data.
No path search. Run python3 -B bridge.py from any directory.
"""

from itertools import combinations, product
import json
from pathlib import Path
import sys

BASE = Path(__file__).resolve().parent / "baseline" / "inan700"
sys.path.insert(0, str(BASE))
import verify as v

# The letters are names of whole width-four rows, not BPZ factor names.
ROWS = dict(
    zip(
        "ABCDEFGHIJK",
        [
            (1, 1, 1, 4),
            (1, 1, 1, 5),
            (1, 1, 1, 6),
            (1, 1, 7, 6),
            (1, 7, 1, 5),
            (4, 6, 1, 6),
            (5, 6, 1, 6),
            (5, 6, 7, 6),
            (6, 6, 1, 6),
            (7, 1, 1, 5),
            (7, 7, 1, 5),
        ],
    )
)
LARGE = "ABCDEJK"
SMALL = "FGHI"
BASE_Q = 5420089920


def main():
    families = v.families()
    atoms = list(map(frozenset, families.values()))
    ids = dict(zip(v.LABELS, range(7)))
    for k in sorted(v.CERT["edits"], key=int):
        for raw in v.CERT["edits"][k]["sets"]:
            if frozenset(raw) not in atoms:
                atoms.append(frozenset(raw))
    assert len(atoms) == 14
    grid = v.expanded(4, atoms, ids, v.CERT["edits"]["4"])
    names = v.SPEC["codes"]["4"]
    grid[names.index("NNVN")][0] = 7
    grid[names.index("NNVN")][2] = 5
    assert [tuple(grid[names.index(name)]) for name in ("NNNV", "VVNV")] == [
        ROWS["D"],
        ROWS["I"],
    ]
    fixed = [(name, w) for name, w in zip(names, grid) if name not in ("NNNV", "VVNV")]
    assert len(fixed) == 57
    close = [[not near.isdisjoint(s) for s in atoms] for near in map(v.nb, atoms)]

    def separators(w, z):
        return tuple(i + 1 for i, (a, b) in enumerate(zip(w, z)) if not close[a][b])

    # Intersect the four sets of blockers for each candidate. This does not use width4.py.
    block = [
        [
            sum(1 << i for i, (_, w) in enumerate(fixed) if close[a][w[p]])
            for a in range(14)
        ]
        for p in range(4)
    ]
    survivors = [
        w
        for w in product(range(14), repeat=4)
        if not (block[0][w[0]] & block[1][w[1]] & block[2][w[2]] & block[3][w[3]])
    ]
    assert survivors == list(ROWS.values())
    states = {
        "".join(sorted((a, b)))
        for a, b in combinations(ROWS, 2)
        if separators(ROWS[a], ROWS[b])
    }
    assert states == {
        "".join(sorted((a, b)))
        for a in LARGE
        for b in SMALL
        if (a, b) not in {("K", "F"), ("K", "I")}
    }

    # Prefix constraints for switching row D to E, with I and the other 57 rows fixed.
    clauses = {}
    for name, w in fixed + [("partner_I", ROWS["I"])]:
        old = separators(ROWS["D"], w)
        new = separators(ROWS["E"], w)
        assert old and new
        if set(old).isdisjoint(new):
            clauses[name] = (old, new)
    assert clauses == {"NNVD": ((4,), (3,)), "NVNA": ((2,), (4,)), "NVVV": ((2,), (3,))}
    # Four-state counting directly, with the same parity states as the underlying graph.
    neutral = v.nb(families["N"])
    onesided = v.nb(families["A"] | families["D"])
    flags = []
    for atom in atoms:
        hist = [0] * 4
        for x in atom:
            z = v.sstar(x)
            hist[int(z in neutral) + 2 * int(z in onesided)] += 1
        flags.append(hist)

    def contribution(row):
        counts = [0, 1, 0, 0]  # no possible parity, even only, odd only, both
        for a in row:
            h = flags[a]
            n, e, o, b = counts
            counts = [
                n * sum(h) + (e + o + b) * h[0],
                e * h[1] + o * h[2],
                e * h[2] + o * h[1],
                b * sum(h[1:]) + (e + o) * h[3],
            ]
        return sum(counts), counts[0] + counts[2]

    jq = {a: contribution(w) for a, w in ROWS.items()}
    assert {jq[a][0] for a in LARGE} == {267089984}
    assert {jq[a][0] for a in SMALL} == {164864}
    expected = dict(
        zip("ABCDEFGHIJK", [-169744, -169744, -169744, 0, 0, 0, 0, 448, 0, 0, 174688])
    )
    diff = {a: pair[1] - jq["D" if a in LARGE else "I"][1] for a, pair in jq.items()}
    assert expected == diff
    assert sum(contribution(w)[1] for w in grid) == BASE_Q

    def gain(state):
        return sum(diff[a] for a in state)

    levels = sorted(set(map(gain, states)))
    assert levels == [-169744, -169296, 0, 448, 174688, 175136]
    counts = {int(k): (spec["j"], spec["q"]) for k, spec in v.CERT["edits"].items()}
    for k, add in ((5, 34967264), (6, 19248640)):
        j, q = counts[k]
        counts[k] = (j, q + add)
    j = counts[4][0]
    scores = [
        v.terminal(v.branches({**counts, 4: (j, BASE_Q + t)}, True)) for t in levels
    ]
    assert all(x < y for x, y in zip(scores, scores[1:]))
    assert str(scores[-1]) == str(
        json.loads((Path(__file__).resolve().parent / "witness.json").read_text())["M"]
    )

    def distrow(a, b):
        return sum(i != j for i, j in zip(ROWS[a], ROWS[b]))

    def cost(s, t):
        return min(
            distrow(s[0], t[0]) + distrow(s[1], t[1]),
            distrow(s[0], t[1]) + distrow(s[1], t[0]),
        )

    assert [distrow("D", c) for c in "EJK"] == [3, 3, 4]
    assert min(distrow(a, b) for a in LARGE for b in SMALL) >= 2
    for path, steps, deltas in [
        (["DI", "EI", "HK"], [3, 3], [0, 0, 175136]),
        (
            ["DI", "DG", "DH", "CH", "BH", "EH", "HK"],
            [1] * 6,
            [0, 0, 448, -169296, -169296, 448, 175136],
        ),
    ]:
        assert all(s in states for s in path)
        assert [cost(a, b) for a, b in zip(path, path[1:])] == steps
        assert list(map(gain, path)) == deltas
    print(
        "57 fixed rows; 11 surviving rectangles; all feasible pairs have one row from each class."
    )
    print("D-to-E active constraints (old -> new separator):", clauses)
    print("Strictly ordered terminal offsets in q:", levels)
    print(
        "Smallest cross-class row distance:",
        min(distrow(a, b) for a in LARGE for b in SMALL),
    )
    print(
        "Optimal batch without loss = 3; exact best worst q deficit for caps 1 and 2 = 169296."
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python without -O to enable the checks.")
    main()
