"""Reconstruct the final code and the numerical construction tables with ordinary integers."""
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / "baseline" / "inan700"))
import verify as v


def main():
    witness = json.loads((HERE / "witness.json").read_text())
    f = v.families()
    atoms = list(map(frozenset, f.values()))
    ids = {label: i for i, label in enumerate(v.LABELS)}
    targets = v.nb(f["N"]), v.nb(f["A"] | f["D"])
    original = {p["k"]: (p["j"], p["q"]) for p in v.SPEC["patterns"].values()}
    initial = {int(k): (w["j"], w["q"]) for k, w in v.CERT["edits"].items()}
    paired = {**initial}
    for k, increase in [(4, 169744), (5, 34967264), (6, 19248640)]:
        j, q = initial[k]
        paired[k] = j, q + increase
    counts = {}
    edits_total = rows_total = 0
    for ks, spec in witness["edits"].items():
        k = int(ks)
        rows = v.expanded(k, atoms, ids, spec)
        old_rows = [[ids[c] for c in w] for w in v.SPEC["codes"][ks]]
        j, q = v.entire_code(rows, atoms, *targets)
        v.require((j, q) == (spec["j"], spec["q"]), "final counts")
        counts[k] = j, q
        n = sum(r != s for r, s in zip(rows, old_rows))
        m = sum(a != b for r, s in zip(rows, old_rows) for a, b in zip(r, s))
        rows_total += n
        edits_total += m
        print(k, len(rows), n, m, j-original[k][0], q-original[k][1])
    v.require((len(atoms), rows_total, edits_total) == (14, 2305, 3419), "edits")
    results = [
        ("Inan", original, False, 3258840587664197635),
        ("neutral only", original, True, 3258840593678286818),
        ("initial factor edits only", initial, False, 3258840593973292031),
        ("initial packing and neutral", initial, True, 3258840599986701525),
        ("three paired edits added", paired, True, 3258840600508794624),
        ("final two-row exchange", counts, True, 3258840600867091819),
    ]
    for label, tables, neutral, lo in results:
        m = v.terminal(v.branches(tables, neutral))
        v.require(lo**700 < m * 10**12600 < (lo+1)**700, label)
        print(label, "floor(10^18 M^(1/700)) =", lo)
    m = v.terminal(v.branches(counts, True))
    v.require(m == int(witness["M"]) and m > v.REFERENCE, "terminal integer")
    v.require([list(p) for p in v.branches(counts, True)] == witness["profiles"], "profiles")
    print("Final M =", m)


if __name__ == "__main__":
    main()
