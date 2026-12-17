"""Second counting method, using the pinned upstream independent check and NumPy."""

import argparse
from functools import lru_cache
import hashlib
from pathlib import Path
import runpy
import json
import sys
import numpy as np
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / 'published' / 'baseline' / 'inan700'))
from verify import SPEC, DATA, LABELS, REFERENCE, expanded, require

CERT = json.loads((HERE / 'witness.json').read_text())
PREVIOUS_M = int(json.loads((HERE / 'published' / 'witness.json').read_text())['M'])

CHECKER_SHA = "3e3fef63de8b7a573ab0a3cb8db7e96b1a2d1e5893d2b835bb0f8f94e5e29f64"


def run(repo, full=False):
    original = repo / "independent_check/check_c7.py"
    require(
        hashlib.sha256(original.read_bytes()).hexdigest() == CHECKER_SHA,
        "pinned independent checker",
    )
    for name in ["base_c7.json", "construction.json"]:
        require((repo / "c7" / name).read_bytes() == (DATA / name).read_bytes(), "upstream " + name)
    require(__debug__, "run without optimization")
    if full:
        u = runpy.run_path(str(original), run_name="__certificate_replay__")
    else:
        # Select the upstream vectorized test of actual geometric separation
        # for all flat books. This avoids repeating its Python label-only scan.
        source = original.read_text()
        label_scan = 'labsep = all(wsep(u, v) for u, v in itertools.combinations(words, 2))'
        require(source.count(label_scan) == 1, 'upstream separation test location')
        source = source.replace(label_scan, 'labsep = False')
        u = {'__name__': '__certificate_replay__', '__file__': str(original)}
        exec(compile(source, str(original), 'exec'), u)
    require(u["d6"] == 700 and u["M6"] == REFERENCE, "upstream integer")
    p5 = u["prof5"]
    G10 = u["G10A_"]
    jx, jy = u["jx"], u["jy"]
    JQ = (len(jx), int((u["JP"]["exchanges.txt"][2] == 0).sum()))
    new15 = u["phet"](G10, p5, G10[2:], JQ, JQ)
    # Directly classify the new 15-coordinate neutral book against both transversals.
    out = [0] * 4
    for (xs, ys), ch in [((u["X10x"], u["X10y"]), "N"), ((jx, jy), "D"), ((jx, jy), "A")]:
        a, b, c = u["bits_u"](xs, ys, True)
        codes = a.astype(int) + 2 * b.astype(int) + 4 * c.astype(int)
        right = u["F5"][ch]
        r = (
            u["NR5"]["H"][right].astype(int)
            + 2 * u["NR5"]["V"][right].astype(int)
            + 4 * u["NR5"]["N"][right].astype(int)
        )
        for i, n in enumerate(np.bincount(codes, minlength=8)):
            for t, v in enumerate(np.bincount(r, minlength=8)):
                h = bool((i & 1 and t & 4) or (i & 4 and t & 2))
                z = bool((i & 2 and t & 4) or (i & 4 and t & 1))
                out[int(h) + 2 * int(z)] += int(n) * int(v)
    require(out == list(new15[3:]) + [0], "explicit neutral geometry")
    print("Direct neutral classification", out, flush=True)
    families = [frozenset(np.flatnonzero(u["F5"][a]).tolist()) for a in LABELS]
    atom_ids = dict(zip(LABELS, range(7)))
    tables = {}
    for ks, ed in CERT["edits"].items():
        k = int(ks)
        ss = families.copy()
        words = expanded(k, ss, atom_ids, ed)
        sp = next(v for v in SPEC["patterns"].values() if v["k"] == k)
        perm = u["autmap"](u["tau"](sp["auts"][0]))
        flags = []
        near = []
        for Z in ss:
            v = u["mask"](Z)
            require(u["indep"](v), "fiber independence")
            flags.append([int(n) for n in u["dist_of"](u["img"](v, perm))])
            near.append(u["near"](v))
        conflict = np.array([[bool(v[list(Z)].any()) for Z in ss] for v in near])
        A = np.array(words, dtype=np.int16)
        n = len(A)
        for a in range(0, n, 256):
            D = np.ones((min(n - a, 256), n), dtype=bool)
            for j in range(k):
                D &= conflict[A[a : a + 256, j, None], A[:, j]]
            off = np.arange(D.shape[0])
            D[off, a + off] = False
            require(not D.any(), "pair of confusable rectangles")

        @lru_cache(None)
        def fold(w):
            if not w:
                return [0, 1, 0, 0]
            prev = fold(w[:-1])
            res = [0] * 4
            for i, ni in enumerate(prev):
                for j, nj in enumerate(flags[w[-1]]):
                    res[u["SS"][i][j]] += ni * nj
            return res

        hist = [0] * 4
        for row in words:
            for i, val in enumerate(fold(tuple(row))):
                hist[i] += val
        jq = (sum(hist), hist[0] + hist[2])
        tables[k] = jq
        require(jq == (ed["j"], ed["q"]), "independent four-state count")
        print("Four-state recomputation and pairwise check", k, jq, flush=True)
    # Evaluate through Inan's independent label recursion. A fresh pattern name confines
    # the neutral substitution to the first of the three S3b children.
    env = u["evaluate"].__globals__
    oldbuild = env["build"]

    def patched(fn):
        gad, pat, DS, DG = oldbuild(fn)
        p = pat["P15A8"]
        pat["P15NEW"] = (p[0], new15[2:], p[2], p[3])
        DS["P15NEW"] = 3
        return gad, pat, DS, DG

    env["build"] = patched
    for name, sp in list(env["SPEC"]["patterns"].items()):
        env["JQ"][name] = tables[sp["k"]]
        if "P15A8" in name:
            alias = name.replace("P15A8", "P15NEW")
            env["SPEC"]["patterns"][alias] = sp
            env["JQ"][alias] = tables[sp["k"]]
    slots = list(SPEC["slots"])
    slots[0] = slots[0].replace("P15A8", "P15NEW")
    value, d = env["evaluate"](slots, "exchanges.txt")
    require(d == 700 and value == int(CERT["M"]) > PREVIOUS_M, "independent terminal calculation")
    print(
        "Independent c7 calculation verified the improved 360-digit cardinality, d = 700.",
        flush=True,
    )


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("pinned_repository", type=Path, nargs="?", default=HERE / "upstream")
    ap.add_argument('--full', action='store_true', help='use the unmodified upstream code path')
    args = ap.parse_args()
    run(args.pinned_repository.resolve(), full=args.full)
