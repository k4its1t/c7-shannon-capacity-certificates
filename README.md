# Seven-cycle Shannon capacity certificates

Research manuscripts, exact construction data, Python verifiers and Lean 4 proofs for lower bounds on the zero-error Shannon capacity of the seven-cycle. The latest manuscript gives a 700-coordinate code of cardinality $M$ whose rate satisfies

$$
3.258840600867091819 < M^{1/700} < 3.258840600867091820.
$$

This strictly improves Inan’s public construction at the same length, whose rate is approximately 3.258840587664197635. The manuscript also proves that a nondecreasing route to the optimum in a specified two-rectangle subproblem requires a step that changes three factors. The exact Shannon capacity remains open. [Inan’s public data and software](https://doi.org/10.5281/zenodo.24517880)

## Papers and code

| Manuscript | Result | Verification |
| --- | --- | --- |
| [Coordinated Edits of Rectangle Codes, 700 coordinates](coordinated-edits/paper.pdf) · [LaTeX](coordinated-edits/paper.tex) | Final construction, sharp three-factor threshold in the two-rectangle subproblem, and complexity of direct editing. | [Reproducibility ZIP](coordinated-edits/reproducibility.zip) · [Python](coordinated-edits/verify_final.py) · [Lean](coordinated-edits/lean) · [Reproduction guide](coordinated-edits/README.md) |
| [Initial rectangle-packing refinement, 700 coordinates](inan700/paper/paper.pdf) · [LaTeX](inan700/paper/paper.tex) | Occurrence-specific changes to five-dimensional factors and a neutral-book substitution improve Inan’s construction. | [Python](inan700/verify.py) · [Lean](inan700/lean) · [Reproduction guide, 中文](inan700/README.txt) |
| [Rebracketing side codes, 680 coordinates](rebracketing680/paper/paper.pdf) · [LaTeX](rebracketing680/paper/paper.tex) | Improves Röhrig’s certificate at the same length and proves unique maxima for two finite codebook libraries. Inan’s 680-coordinate intermediate bound is higher. | [Python](rebracketing680/stronger/verify_bound.py) · [Lean](rebracketing680/lean) · [Reproduction guide](rebracketing680/README.txt) |
| [Early note on Tang’s 680-coordinate tree](early-note/short-note.pdf) · [LaTeX](early-note/short-note.tex) | Records the initial single-node substitution. The later papers update the comparison with public constructions. | [Integer checker](early-note/reproduction/quick_check.py) · [Chinese research report](early-note/research-report-zh.pdf) · [Node-selection experiment](rebracketing680/python/node-selection) |

## Reproduce the main result

From the repository root, run the following with Python 3.12.

```sh
cd coordinated-edits
python3 -B verify_final.py
python3 -B bridge.py
```

The first command verifies the five side books, six strict root enclosures and the final 360-digit cardinality. The second checks the separation constraints and sharp loss bound in the two-rectangle subproblem. The sparse witness records the factor changes in the order of the published label words. A second replay uses NumPy and the pinned upstream inputs included in the repository. [Sparse witness](coordinated-edits/witness.json) · [Reproduction guide](coordinated-edits/README.md)

The Lean project pins version 4.8.0. From the repository root, run these commands.

```sh
cd coordinated-edits/lean
lake build
lake env lean Audit.lean
```

Lean checks the modified rectangle codes and their neighborhood counts, the terminal integer, the root enclosure and the two-rectangle obstruction. Large finite checks use `native_decide`. The capacity interpretation uses the cited product theorems. [Lean audit output](coordinated-edits/lean-audit.txt)

## Preprint submission materials

An unsigned arXiv submission package and the prepared metadata are available for the author to complete. [arXiv source ZIP](coordinated-edits/arxiv/source.zip) · [Metadata](coordinated-edits/arxiv/fields.txt)

## Provenance

These are unsigned AI-assisted research drafts. The manuscripts include the proof assumptions, references and disclosure. Component directories preserve the upstream license and attribution notices. [Inan data notices](inan700/data/NOTICE) · [BPZ data notices](rebracketing680/data/NOTICE) · [Prior-art search notes, 中文](rebracketing680/novelty/查新说明.txt)
