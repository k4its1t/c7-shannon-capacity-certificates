# A Higher Seven-Cycle Capacity Bound and a Sharp Four-Factor Obstruction

This companion to the 700-coordinate rectangle-code paper contains a new independent-set witness, a finite certificate for a four-factor editing obstruction, and the implementation of the greedy closure algorithm. The new 700th root is strictly between 3.258840604877847172 and 3.258840604877847173. The upper endpoint concerns the root of this particular witness.

The manuscript is `research-note.pdf`. Its editable source is `research-note.tex`. Run `pdflatex research-note.tex` twice to rebuild it with TeX Live.

## Verify the construction and the width-five window

From the directory containing this README, run the following with Python 3.10 or later. The scripts below use only the Python standard library.

```sh
python3 -B verify_continuation.py
python3 -B schedule.py
```

- `previous-witness.json` specifies the prior 700-coordinate rectangle code. `witness.json` specifies the new code. Each width gives replacements relative to the original Inan label list. All final factors belong to the fourteen-factor library of the preceding certificate.
- `verify_continuation.py` checks the independence of both sets of rectangles, validates the side sums and the terminal profiles, compares the two terminal integers and tests both root enclosures.
- `four-window.json` gives the seven preceding exchanges from the prior width-five book, the two editable rows, the score anchors and the alternate state above the critical floor. The verifier checks each preceding exchange, enumerates all 55 eligible tuples and scores all 585 legal unordered pairs. The other four books for this window come from `previous-witness.json`.
- `all_positions.py` scans same-size substitutions at all factor positions of one row, with the other rows fixed. To reproduce final single-row saturation, run e.g. `python3 -B all_positions.py 9 --rounds 1 --output width9-patch.json`. Repeat for widths 4, 5, 6 and 7. The final witness gives zero positive proposals at every width.
- `schedule.py` implements bounded branching followed by greedy closure for direct edits when each active constraint has a unique old separator. Running it compares the closure with an exhaustive reversible search on small examples and checks the vertex-cover reduction on explicit seven-cycle words.

## Replay the independent geometry and the ten-coordinate search

Use Python with NumPy installed. These commands access their data locally.

```sh
python3 -B replay_geometry.py
python3 -B jplus_radius2.py
```

`replay_geometry.py` runs the pinned Inan checker with its vectorized geometric separation test for each book, reclassifies the neutral book used in the first branch, checks the five updated rectangle books and independently recomputes the terminal integer with a four-state recursion. The optional `--full` runs the original upstream path, including the separate label-only scans. `jplus_radius2.py` reconstructs Inan's ten-coordinate side book, counts blockers for the entire 282,475,249-word domain by strips, checks the paired blockers and exhausts the candidate exchanges. Run without `-O` to enable certificate assertions. Runtime depends on available CPU and memory.

## Build the Lean 4.8.0 checks

```sh
cd lean
lake build
lake env lean Audit.lean
```

The Lean version is pinned in `lean/lean-toolchain`. No Mathlib package is required.

- `Certificate.lean` checks the base sets, new side books, upper label separation and terminal arithmetic. Strict comparison against the preceding 700-coordinate integer uses kernel reduction.
- `FourMove.lean` enumerates the width-five window and checks the unique optimum and the cap-three score cut. The iteration theorem propagates the cut obstruction along a path. The geometric instance is reconstructed from the 164 fixed rows in `FourData.lean`.
- `Batch.lean` proves union closure of the clause model, the path-lifting and deadlock lemmas, and the logical core of the hitting-set reduction. `Coordination.lean` gives the earlier geometric clause-encoding lemmas.
- `Audit.lean` prints theorem dependencies. Large finite checks use `native_decide`. The cited product theorems connect the verified finite quantities to Shannon capacity. The paper gives the complexity reductions. The radius-two result for the ten-coordinate side book is a Python check.

## Sources and file integrity

The preceding code and witness are pinned at [revision 3f675ffc63f3](https://github.com/k4its1t/c7-shannon-capacity-certificates/tree/3f675ffc63f3d9f6189dbca61c8e7cc9d8c0002a/coordinated-edits). The replay data and original checker are from [Inan's revision a710d89afaf3](https://github.com/emirhaninan/shannon-capacity-c7/tree/a710d89afaf32cf1dd85c3b0c7cff556f1f49afb). See the citation and CC BY 4.0 license in `upstream/`. The included Buys–Polak–Zuiddam material retains its Apache 2.0 license. The manuscript records the use of AI assistance.

Use `shasum -a 256 -c SHA256SUMS` on macOS or `sha256sum -c SHA256SUMS` on Linux to verify the archive files. Check outputs are included as plain text.
