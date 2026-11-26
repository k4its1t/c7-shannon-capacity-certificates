# Coordinated Edits of Rectangle Codes for the Shannon Capacity of the Seven-Cycle

The manuscript is available as `paper.pdf` and as a self-contained LaTeX file, `paper.tex`. All paths below are relative to the directory containing this README.

The final independent set has cardinality M in the 700th strong power of the seven-cycle. Its 700th root lies strictly between 3.258840600867091819 and 3.258840600867091820. Inan's deposited code at the same length has root 3.258840587664197635… . The upper endpoint bounds the root of this particular certificate. The exact capacity remains open.

## Verify the numbers and the finite search

Use Python 3.12 and run the following from the supplement root. These checks use the standard library. Run Python with assertions enabled.

```sh
python3 -B verify_final.py
python3 -B bridge.py
python3 -B check_encoding.py
python3 -B width4.py baseline > enumeration.json
cmp enumeration.json result.json
```

- `verify_final.py` reads the final `witness.json`, checks separation, reconstructs all five side books, checks the changes against Inan's code, and tests the six strict root enclosures by integer exponentiation. Its expected output is in `final-check.txt`.
- `width4.py` enumerates all one- and two-row replacements from the paired-edit starting code. Its output gives the exhaustive score counts, the unique optima, and the route lengths in the two-row subproblem.
- `bridge.py` reconstructs the eleven surviving rectangles and checks the separator implications, the ordering of all six terminal levels and the sharp outside-count deficit. `check_encoding.py` runs finite cross-checks of the general scheduling arguments. Expected outputs are in `bridge-check.txt` and `encoding-tests.txt`.
- The initial rectangle search can also be rerun with `python3 -B baseline/inan700/search.py`. Its output is in `initial-search.txt`. It produces the initial packing used before the paired edits and final two-row exchange.

To regenerate the final sparse witness and the corresponding Lean input from the exhaustive enumeration, use a new destination directory.

```sh
python3 -B prepare_witness.py baseline enumeration.json regenerated
cmp regenerated/witness.json witness.json
cmp regenerated/lean/BookData.lean lean/BookData.lean
```

## Replay the geometric construction independently

Use a Python 3.12 environment with NumPy installed, then run the command below. All data inputs are included. The replay checks the SHA-256 digest of Inan's pinned upstream checker, rebuilds the inherited side codes, independently classifies the modified neutral book against its transversals, tests the final rectangle pairs, and evaluates the 700-coordinate tree. It uses the same sparse witness. Its neighborhood and terminal arithmetic follow the upstream implementation. The complete output of a successful run is in `geometry-replay.txt`. Elapsed time depends on the machine.

```sh
python3 -B replay_geometry.py
```

## Verify the Lean certificates

With the Lean 4.8.0 toolchain and Lake installed, run the following commands.

```sh
cd lean
lake build
lake env lean Audit.lean
```

The project has no external Lean package dependencies. `Certificate.lean` verifies finite separation, code counts, terminal arithmetic and strict root inequalities. `Barrier.lean` checks the table derived from the fixed rows, the cut that forces a loss at batch size two, and paths attaining the stated thresholds. `Coordination.lean` verifies ingredients of the logical encoding. `lean-build.txt` records a clean build and `lean-audit.txt` lists theorem dependencies, including the use of native Boolean reduction for large finite checks.

The interpretation as a capacity bound uses the graph product theorems cited in the manuscript. The component characterization and NP-completeness proof appear in the paper. Exhaustive neighborhood counts and shortest path lengths are verified in Python.

## Typesetting and file integrity

Run `pdflatex paper.tex` twice in a directory containing the source to regenerate the paper with a standard TeX Live installation. References, tables and the path diagram are embedded in the source. `SHA256SUMS` records the digest of every other file in this archive. From the supplement root, use `shasum -a 256 -c SHA256SUMS` on macOS or `sha256sum -c SHA256SUMS` on Linux.

## Sources

The initial code, search and reduced inputs in `baseline/inan700/` are from the earlier [rectangle-code certificate, revision 830dec22e08c](https://github.com/k4its1t/c7-shannon-capacity-certificates/tree/830dec22e08cd0f3b3fb7469d13defb0e5ccf603). Its `data/witness.json` is the initial packing. The root-level `witness.json` is the final construction of this manuscript.

The upstream replay inputs and independent checker are from [Emirhan Inan, revision a710d89afaf3](https://github.com/emirhaninan/shannon-capacity-c7/tree/a710d89afaf32cf1dd85c3b0c7cff556f1f49afb). Inan's dataset citation and CC BY 4.0 license are in `upstream/CITATION.cff` and `upstream/LICENSE`. The included Buys–Polak–Zuiddam material carries its Apache 2.0 license in `upstream/c13/data/bpz/LICENSE`. Additional source notices are included with the reduced inputs and in the Lean directory. The manuscript describes the use of AI assistance.
