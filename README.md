# Seven-cycle Shannon capacity certificates

Research manuscripts, exact construction data, Python verifiers and Lean 4 proofs for lower bounds on the zero-error Shannon capacity of the seven-cycle. The latest manuscript gives a 700-coordinate code with a strictly larger cardinality than Inan’s published code at the same block length. The exact comparison gives

$$
3.258840599986701525 < M^{1/700} < 3.258840599986701526.
$$

Inan’s construction has a 700th root of approximately 3.258840587664197635. The new witness establishes a strict improvement over that certificate. Global optimality remains open. [Inan’s public data and software](https://doi.org/10.5281/zenodo.24517880)

## Papers and code

| Manuscript | Result | Verification |
| --- | --- | --- |
| [Rectangle-packing refinement, 700 coordinates](inan700/paper/paper.pdf) · [LaTeX](inan700/paper/paper.tex) | Occurrence-specific changes to five-dimensional factors and a neutral-book substitution improve Inan’s construction. | [Python](inan700/verify.py) · [Lean](inan700/lean) · [Reproduction guide, 中文](inan700/README.txt) |
| [Rebracketing side codes, 680 coordinates](rebracketing680/paper/paper.pdf) · [LaTeX](rebracketing680/paper/paper.tex) | Improves Röhrig’s certificate at the same length and proves unique maxima for two finite codebook libraries. Inan’s 680-coordinate intermediate bound is higher. | [Python](rebracketing680/stronger/verify_bound.py) · [Lean](rebracketing680/lean) · [Reproduction guide](rebracketing680/README.txt) |
| [Early note on Tang’s 680-coordinate tree](early-note/short-note.pdf) · [LaTeX](early-note/short-note.tex) | Records the initial single-node substitution. The later papers update the comparison with public constructions. | [Integer checker](early-note/reproduction/quick_check.py) · [Chinese research report](early-note/research-report-zh.pdf) · [Node-selection experiment](rebracketing680/python/node-selection) |

## Reproduce the main result

From the repository root, run the standalone verifier with Python 3.9 or later.

```sh
python3 -B inan700/verify.py
```

It prints the five side-book counts, the full 360-digit integer, and the strict 700th-root interval. The [sparse witness](inan700/data/witness.json) records the factor changes in the order of the published label words. The [second geometric replay](inan700/replay_geometry.py) uses a pinned upstream checkout and NumPy. Its commands are in the [reproduction guide](inan700/README.txt).

The Lean project pins version 4.8.0. From the repository root, run

```sh
cd inan700/lean
lake build
lake env lean Audit.lean
```

Lean checks the modified rectangle codes and their neighborhood counts, the terminal integer, and the comparison with the published integer. Large finite checks use `native_decide`. The capacity interpretation uses the published product theorems. [Lean verification scope](inan700/lean/README.txt)

## Provenance

These are unsigned AI-assisted research drafts. The manuscripts include the proof assumptions, references and disclosure. Component directories preserve the upstream license and attribution notices. [Inan data notices](inan700/data/NOTICE) · [BPZ data notices](rebracketing680/data/NOTICE) · [Prior-art search notes, 中文](rebracketing680/novelty/查新说明.txt)
