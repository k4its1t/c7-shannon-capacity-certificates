# Seven-cycle Shannon capacity certificates

Research manuscripts, exact construction data, Python verifiers and Lean 4 proofs for lower bounds on the zero-error Shannon capacity of the seven-cycle. The latest manuscript gives a 700-coordinate code of cardinality $M$ whose rate satisfies

$$
3.258840604877847172 < M^{1/700} < 3.258840604877847173.
$$

This improves the preceding 700-coordinate certificate in this repository, whose rate is approximately 3.2588406008670918, and Inan’s public construction at the same length. In a width-five subproblem with 164 fixed rows, the smallest batch cap that permits a nondecreasing path to the optimum is four factor changes. The manuscript gives the exact loss forced by a cap of three. The exact Shannon capacity remains open. [Latest manuscript](continuation/research-note.pdf) · [Inan’s public data and software](https://doi.org/10.5281/zenodo.24517880)

## Papers and code

| Manuscript | Result | Verification |
| --- | --- | --- |
| [A Higher Seven-Cycle Capacity Bound and a Sharp Four-Factor Obstruction](continuation/research-note.pdf) · [LaTeX](continuation/research-note.tex) | Improved 700-coordinate construction, sharp four-factor threshold, greedy reachability for bounded batches, and an exhaustive radius-two check for Inan’s ten-coordinate side book. | [Reproducibility ZIP](continuation/reproducibility.zip) · [Python](continuation/verify_continuation.py) · [Lean](continuation/lean) · [Reproduction guide](continuation/README.md) |
| [Coordinated Edits of Rectangle Codes, 700 coordinates](coordinated-edits/paper.pdf) · [LaTeX](coordinated-edits/paper.tex) | Preceding construction, sharp three-factor threshold in the two-rectangle subproblem, and complexity of direct editing. | [Reproducibility ZIP](coordinated-edits/reproducibility.zip) · [Python](coordinated-edits/verify_final.py) · [Lean](coordinated-edits/lean) · [Reproduction guide](coordinated-edits/README.md) |
| [Initial rectangle-packing refinement, 700 coordinates](inan700/paper/paper.pdf) · [LaTeX](inan700/paper/paper.tex) | Occurrence-specific changes to five-dimensional factors and a neutral-book substitution improve Inan’s construction. | [Python](inan700/verify.py) · [Lean](inan700/lean) · [Reproduction guide, 中文](inan700/README.txt) |
| [Rebracketing side codes, 680 coordinates](rebracketing680/paper/paper.pdf) · [LaTeX](rebracketing680/paper/paper.tex) | Improves Röhrig’s certificate at the same length and proves unique maxima for two finite codebook libraries. Inan’s 680-coordinate intermediate bound is higher. | [Python](rebracketing680/stronger/verify_bound.py) · [Lean](rebracketing680/lean) · [Reproduction guide](rebracketing680/README.txt) |
| [Early note on Tang’s 680-coordinate tree](early-note/short-note.pdf) · [LaTeX](early-note/short-note.tex) | Records the initial single-node substitution. The later papers update the comparison with public constructions. | [Integer checker](early-note/reproduction/quick_check.py) · [Chinese research report](early-note/research-report-zh.pdf) · [Node-selection experiment](rebracketing680/python/node-selection) |

## Reproduce the main result

From the repository root, run the following with Python 3.10 or later.

```sh
cd continuation
python3 -B verify_continuation.py
python3 -B schedule.py
```

The first script checks the five side books, the terminal cardinality and strict root enclosures, and the sharp loss bound in the width-five subproblem. The second compares greedy reachability with exhaustive reversible search on small examples. The guide covers a separate geometric replay and the ten-coordinate enumeration, both of which use NumPy. [Construction witness](continuation/witness.json) · [Width-five window](continuation/four-window.json) · [Reproduction guide](continuation/README.md)

The Lean project pins version 4.8.0. From the repository root, run these commands.

```sh
cd continuation/lean
lake build
lake env lean Audit.lean
```

Lean checks the rectangle codes and their neighborhood counts, the terminal integer, the root enclosure, and the four-factor obstruction. It also proves the union-closure and reachability lemmas. Large finite checks use `native_decide`. The capacity interpretation uses the cited product theorems. [Lean audit output](continuation/lean-audit.txt)

## Preprint submission materials

An unsigned arXiv submission package and prepared metadata for the preceding *Coordinated Edits of Rectangle Codes* manuscript are available for the author to complete. [arXiv source ZIP](coordinated-edits/arxiv/source.zip) · [Metadata](coordinated-edits/arxiv/fields.txt)

## Provenance

These are unsigned AI-assisted research drafts. The manuscripts include the proof assumptions, references and disclosure. Component directories preserve the upstream license and attribution notices. [Inan data notices](inan700/data/NOTICE) · [BPZ data notices](rebracketing680/data/NOTICE) · [Prior-art search notes, 中文](rebracketing680/novelty/查新说明.txt)
