"""Regenerate Lean input tables and the sparse witness, using a pinned base checkout."""

import argparse
import json
import sys
from pathlib import Path


def generate(repo, results, destination):
    sys.path.insert(0, str((repo / "inan700").resolve()))
    import verify as v
    import make_inputs

    r = json.loads(results.read_text())
    f = v.families()
    atoms = {ch: i for i, ch in enumerate(v.LABELS)}
    sets = list(map(frozenset, f.values()))
    for k in sorted(v.CERT["edits"], key=int):
        for raw in v.CERT["edits"][k]["sets"]:
            if frozenset(raw) not in sets:
                sets.append(frozenset(raw))
    x0, x1 = v.nb(f["N"]), v.nb(f["A"] | f["D"])
    new_n = sets.index(frozenset(v.CERT["edits"]["4"]["sets"][0]))
    paired = {4: ("NNVN", 2), 5: ("NNNNV", 4), 6: ("NVVVNN", 1)}
    pairs, edits = {}, {}
    for ks, ed in v.CERT["edits"].items():
        k = int(ks)
        words = v.SPEC["codes"][ks]
        rows = v.expanded(k, sets, atoms, ed)
        if k in paired:
            word, pos = paired[k]
            row = rows[words.index(word)]
            row[0], row[pos] = new_n, atoms["H"]
        if k == 4:
            for name, word in r["two_rows"]["target_matching"]:
                rows[words.index(name)] = word
        j, q = v.entire_code(rows, sets, x0, x1)
        pairs[k] = (j, q)
        delta = []
        local = []
        for i, (w, new) in enumerate(zip(words, rows)):
            for p, (ch, a) in enumerate(zip(w, new)):
                if a != atoms[ch]:
                    if a not in local:
                        local.append(a)
                    delta.append([i, p, local.index(a)])
        edits[ks] = dict(j=j, q=q, sets=[sorted(sets[a]) for a in local], edits=delta)
    profiles = v.branches(pairs, True)
    m = v.terminal(profiles)
    assert str(m) == r["two_rows"]["maximum"]
    cert = dict(edits=edits, profiles=profiles, M=str(m))
    (destination / "lean").mkdir(parents=True, exist_ok=True)
    (destination / "witness.json").write_text(
        json.dumps(cert, separators=(",", ":")) + "\n"
    )
    make_inputs.CERT = cert
    make_inputs.here = destination
    make_inputs.make()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable certificate checks")
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("repo", "results", "destination"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    generate(args.repo, args.results, args.destination)
