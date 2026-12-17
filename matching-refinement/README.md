# Position-dependent product trees for the Shannon capacity of the seven-cycle

The verified threshold is **3.258851881535** using the matching criterion of Nazeeh Abdul-Hadi. The accompanying note gives the proof and the precise fixed-parameter optimization problem. The public package includes the [research note](research-note.pdf), witness, controls, checkers and generated Lean file. The Python checkers use a pinned upstream archive.

## Reproduce the checks

Use CPython 3.12, a C11 compiler available as `cc`, curl for the download, and optionally Lean 4.8.0. Python uses only the standard library. In the unpacked directory run

```sh
python3 -IB replay.py --controls --emit-lean regenerated.lean
cmp Matching.lean regenerated.lean
lean -j2 Matching.lean
```

For just the final witness, run `python3 -IB replay.py`. To build the paper, run `pdflatex main.tex` twice from the `paper` directory. The verified run is recorded in [verification.log](verification.log). The SHA-256 of the regenerated Lean file is `aea012006ea886430e4d4dfdd203ba08b8ba9d1921a84d67c2cd676229fa1689`.

The driver downloads Abdul-Hadi’s source archive with curl and verifies its SHA-256 before extracting it into a temporary directory. It then uses the upstream Python checkers and compiles two C scanners.

### Offline replay

Save the [pinned archive](https://raw.githubusercontent.com/nazeeh111/open-mathematics/6c45933cdcd97435cec65e444d8c1407e79f3bcc/problems/40-shannon-capacity-c7/matching/arxiv.tar.gz) as `inner.tar.gz` beside `replay.py`, or supply its location with `--archive PATH`. The same checks then run offline. The included Lean file can be checked directly with Lean 4.8.0.

## Inputs and results

- [witness.json](witness.json) records the threshold numerator, prices, initial integer coefficients and all 32 changed lists. The first three fields have scale 10^30. List keys are comma-separated physical widths or private identifiers. The integer 1 represents a leaf, a pair represents an ordered branch, and null preserves a private entry. All other entries come from the pinned inner plan.
- [controls.json](controls.json) provides two comparison witnesses. The driver also checks the reference revision against its original totals. All three controls use the first arithmetic implementation.
- [trees.py](trees.py) computes the parity profiles and validates separation. [optimality.py](optimality.py) checks the common derivative bounds, endpoint inequalities, shape counts, tied maximizers and uniform-width loss using integers. The result concerns the rounded total with fixed prices, multipliers, policies, private entries and internal codes.
- [independent.py](independent.py) uses the upstream audit implementation, reflected raw trees, signed contact counts, and direct substitution of the proposed multipliers. Both implementations use the same upstream geometry inputs and matching theorem.
- [lean_export.py](lean_export.py) exports the concrete arithmetic to [Matching.lean](Matching.lean). The 703 theorems comprise 297 positive row products, 36 positive slot counts, one total, 72 supply and demand identities and 297 strict gain tests. All use kernel reduction. The inputs are the expanded vectors and multipliers. The geometric tests, tree optimization, and general capacity argument are proved or checked separately.

The final computation uses 297 positive signatures and 36 types. Both replays give the same SHA-256 of the ASCII hexadecimal total including its 0x prefix and excluding a newline.

```
f90a0b5a9ff764670c1023aeaadb651e12aa9085b420c992ed23b952f4e2d4cf
```

## Sources and credit

The file `inner.tar.gz` is the unmodified [source archive of Nazeeh Abdul-Hadi](https://raw.githubusercontent.com/nazeeh111/open-mathematics/6c45933cdcd97435cec65e444d8c1407e79f3bcc/problems/40-shannon-capacity-c7/matching/arxiv.tar.gz), revision `6c45933cdcd97435cec65e444d8c1407e79f3bcc`, SHA-256 `7367a0b61e505ea2af883dca5caeb26f3a0d6b8135247cc1bdbdf863414781df`. The [matching paper and checkers](https://github.com/nazeeh111/open-mathematics/tree/6c45933cdcd97435cec65e444d8c1407e79f3bcc/problems/40-shannon-capacity-c7/matching) supply the criterion, block data, schedule, private trees and two internal codes. The auxiliary alphabet, conditional marks and underlying joint construction are due to [Mira](https://github.com/Mira-Cult/math/tree/44be71fb362c08654b3280fdbece605ba0db4583/notes/combinatorics/shannon-capacity). See the original notices in `anc/matching/NOTICE.md`, `anc/marks/NOTICE.md` and `anc/data/notices` inside the archive. The original authors retain the rights to their materials.

OpenAI Codex carried out the position-dependent tree search, certificate development, computation, and writing for this note.
