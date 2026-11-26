Rebracketing side codes in a 680-coordinate construction for the seven-cycle
Anonymous English manuscript and reproducibility supplement, 26 November 2026

Fast checks (Python standard library, Python 3.9+)
  python3 -B stronger/verify_bound.py
  python3 -B stronger/search_brackets.py --exhaustive
  python3 -B audit_inputs.py
The first command checks the deposited source trees, old and new side counts,
BPZ separation and the terminal integer. The second regenerates the legal
bracketings, then checks all 291,600 H/V book assignments with tied terminal
copies. The unique maximizing assignment has the cardinality in certificate.json.
The third cross-checks the Lean inputs, literal BPZ words and reported integers.

Formal verification
  cd lean
  lake build
  lake env lean Audit.lean
The pinned toolchain is Lean 4.8.0, with no external Lean packages. See the
README and build transcript in lean/. Counts at the higher-dimensional atoms
are inputs to Lean. The following geometric replay derives them independently
of the four-character evaluator, using the two upstream source distributions.

Full geometry (run from the supplement root after obtaining both checkouts)
  git clone https://github.com/gomyway/c9-shannon-c7-lower-bound-certificate.git tang
  git -C tang checkout --detach b5d6c2c2c981f89f5c62f3db9d26dab045464f81
  git clone https://github.com/AndreRoehrig/optimization-constants-certificates.git roehrig
  git -C roehrig checkout --detach 812a0aa62e5ca32d6c3d09efa98045dca0bc6489
  python3 -B stronger/verify_bound.py --full tang roehrig
  python3 -I -B tang/check_c9.py roehrig/certificates/c9.json
The first replay checks the published high-dimensional inputs from the raw
five-coordinate graph, two evaluations of the new side counts, the coordinate
order, literal top rules and integer sizes. The second checks the unmodified
public comparator. The local stronger/full-replay.log shows the first replay.

Original-library experiments
  python3 -B python/node-selection/benchmark.py
  python3 -B python/node-selection/optimize.py
  python3 -B python/node-selection/global_proof.py
  python3 -B python/node-selection/replay_winner.py tang
  python3 -B python/external/compare_prior.py tang roehrig/scripts/c9_patterns.py roehrig/certificates/c9.json python/node-selection
The comparison script writes into its own directory. The older Tang-tree dataset
and experimental protocol describe a distinct group of single-edit experiments.
The cardinalities for the expanded construction are in stronger/.

External 700-coordinate comparison
  git clone https://github.com/emirhaninan/shannon-capacity-c7.git inan
  git -C inan checkout --detach a710d89afaf32cf1dd85c3b0c7cff556f1f49afb
  python3 -B inan/independent_check/check_c7.py
  python3 -B inan/c7/verify.py
These last two external programs require NumPy and use the upstream base data.
The strict order of roots is also checked in Lean by M_new^35 < M_Inan^34.
The search audit and retrieval snapshots are in novelty/. The 680-coordinate
witness exceeds Röhrig's bound. Inan's 680-coordinate nesting stage and his 700-coordinate final witness
both give higher roots. All claims of finite optimality identify profiles by their count tuples.

Paper
  cd paper
  pdflatex -interaction=nonstopmode -halt-on-error paper.tex
  pdflatex -interaction=nonstopmode -halt-on-error paper.tex
The data/ directory preserves the upstream attribution and license for the
five-coordinate input. External code remains available at the pinned commits.
