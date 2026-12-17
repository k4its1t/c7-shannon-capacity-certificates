# Expanding the Factor Library in a Seven-Cycle Shannon Capacity Certificate

The 700-coordinate construction in this package gives a strict lower bound of **3.258840604885446932** on the Shannon capacity of the seven-cycle. The 700th root of the construction's cardinality is strictly below 3.258840604885446933. Four new five-coordinate factors improve the previous construction. Replacing two words with three in one factor of width seven raises that side-book size by 851,968. [Published predecessor](https://github.com/k4its1t/c7-shannon-capacity-certificates/tree/d9259511addb40826e47de7286e2719d7cb20041/continuation)

The research note is `research-note.pdf`. Build it from `research-note.tex` and `result-numbers.tex` with two runs of `pdflatex research-note.tex`.

## Verify the construction

Run from this directory with Python 3.10 or newer. The first command computes both terminal integers, checks the geometric witness and the exact root enclosure, and prints the changes in the five side books. The second command compares the search routines with direct enumeration on small problems.

```sh
python3 -B verify_expansion.py
python3 -B check_methods.py
```

The second geometry and counting implementation uses NumPy and the pinned upstream checker. It runs entirely from the included source and data.

```sh
python3 -B replay_geometry.py
```

The Lean project pins Lean 4.8.0 and uses no Mathlib dependency. `FactorDomain.lean` proves the exact feasibility condition for replacing a factor. `Certificate.lean` checks factor independence, rectangle separation, parity and terminal integer arithmetic. `Audit.lean` lists the theorem dependencies, including `Lean.ofReduceBool` for large finite checks. Strict comparison of the two explicitly given cardinalities uses kernel reduction. The proof that the final code yields the Shannon-capacity lower bound uses the product constructions cited in the note.

```sh
cd lean
lake build
lake env lean Audit.lean
```

## Replay the local searches

The radius-four check tests whether a factor occurrence can improve lexicographically in size and outside count after deleting at most four incumbent words. It is enough to test up to five insertions, since an improving exchange with more insertions contains a size-increasing subexchange. The small-domain check optimizes over arbitrary replacements when the allowed domain has at most 64 words. Run either command with a width from `4`, `5`, `6`, `7`, and `9`.

```sh
python3 -B factor_exchanges.py 7 --radius 4 --witness witness.json --rounds 1 --output radius-check.json
python3 -B exact_small_factors.py 7 --witness witness.json --rounds 1 --output small-check.json
```

`expand_factors.py` tests single-word insertions and substitutions. The following commands reconstruct the final witness from the archived discovery patches and replay the side-book counts at each stage. The patch addresses are zero-based.

```sh
python3 -B assemble.py --output single.json patches/single-*.json
python3 -B assemble.py --base single.json --output pair.json patches/pair-7.json
python3 -B assemble.py --base pair.json --output reconstructed.json patches/radius4-7.json
cmp reconstructed.json witness.json
```

To test the preceding witness for an improving same-size single-rectangle replacement in the original fourteen-factor library, compile the C++20 search and pass each width to the Python driver. The widest check can take substantially longer and supports independent shards with `--workers`.

```sh
c++ -std=c++20 -O3 reorder.cpp -o reorder-search
python3 -B reorder.py 7 --output reorder-check.json
```

## Data and integrity

`published/` contains the pinned comparator and its replay inputs. The included upstream data and independent checker come from [Inan's revision a710d89afaf3](https://github.com/emirhaninan/shannon-capacity-c7/tree/a710d89afaf32cf1dd85c3b0c7cff556f1f49afb). The Inan and Buys–Polak–Zuiddam notices and licenses accompany the respective files. `logs/` gives the observed checks. The research note records the use of AI assistance.

Use `shasum -a 256 -c SHA256SUMS` on macOS or `sha256sum -c SHA256SUMS` on Linux to check the files in the archive.
