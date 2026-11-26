"""Regenerate the Lean finite data from the public code and the sparse witness."""

from pathlib import Path
from verify import CERT, SPEC, BASE, REFERENCE, LABELS, S3, K4, families, expanded

here = Path(__file__).resolve().parent


def list_nat(ns):
    return '(readN "' + ",".join(map(str, ns)) + '")'


def chunks(ws):
    return "(" + " ++\n    ".join(list_nat(ws[i : i + 700]) for i in range(0, len(ws), 700)) + ")"


def code(w):
    return sum(a * 16**i for i, a in enumerate(w))


def make():
    sets = [frozenset(s) for s in families().values()]
    ids = dict(zip(LABELS, range(7)))
    rows = []
    for ks, edit in CERT["edits"].items():
        k = int(ks)
        grid = expanded(k, sets, ids, edit)
        rows.append(chunks([code(w) for w in grid]))
    pairs = ["(" + str(v["j"]) + "," + str(v["q"]) + ")" for v in CERT["edits"].values()]
    old = {v["k"]: (v["j"], v["q"]) for v in SPEC["patterns"].values()}
    txt = [
        "import Lean",
        "namespace Inan700",
        'def readN (s : String) : List Nat := (s.splitOn ",").map String.toNat!',
        "def atoms : Array (List Nat) := #[" + ",\n".join(list_nat(sorted(z)) for z in sets) + "]",
        "def widths : List Nat := [4,5,6,7,9]",
        "def codes : List (List Nat) := [" + ",\n".join(rows) + "]",
        "def pairs : List (Nat × Nat) := [" + ",".join(pairs) + "]",
        "def oldPairs : List (Nat × Nat) := " + str([old[k] for k in sorted(old)]),
        "def seedI := " + list_nat(BASE["I0"]),
        "def seedX := " + list_nat(BASE["X"]),
        "def ph := " + list_nat(BASE["PH"]),
        "def pv := " + list_nat(BASE["PV"]),
        "def privatePairs : List (Nat × Nat) := " + str(list(map(tuple, BASE["private_pairs"]))),
        "def pubM : Nat := " + str(REFERENCE),
        "def newM : Nat := " + CERT["M"],
        "def topRule : List (List (List Nat)) := "
        + str([[[ids[ch] for ch in w] for w in S3[a].split()] for a in LABELS]),
        "def topCode : List (List Nat) := " + str([[ids[ch] for ch in w] for w in K4]),
        "end Inan700",
    ]
    (here / "lean/BookData.lean").write_text("\n".join(txt) + "\n")


if __name__ == "__main__":
    make()
