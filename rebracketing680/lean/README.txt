Lean 4 certificate for the seven-cycle manuscript
================================================
Install Lean 4.8.0 (the lean-toolchain file specifies this version). No Mathlib or
external packages are required. From this directory run

  lake build
  lake env lean Audit.lean

build-and-axioms.txt is the transcript of a clean build on Apple Silicon.
C7/Rebracket.lean proves the parity law and verifies source-tree evaluation,
the 349-digit terminal integer, its strict advantage over Röhrig at dimension
680, its exact decimal enclosure and the comparisons with Inan at dimensions 680 and 700.
C7/Optimal.lean and C7/Prior.lean prove uniqueness of the maxima over 2^56
and 2^48 tuples of assignments to four independently edited terminal slots.
The counts are over equivalence classes identified by their numerical tuples.
C7/Geometry.lean and C7/WordRules.lean check the base and BPZ rule data.

Large computations use native_decide. The printed dependency Lean.ofReduceBool
in the audit identifies the native evaluator trust assumption. beats_roehrig uses
kernel reduction alone. There are no project-defined axioms or incomplete proofs.
The higher-dimensional geometric counts used as inputs are replayed by Python
from the published coordinates. The graph-capacity interpretation additionally
uses Gao, Tandon and BPZ's product theorems; the Lean entry points prove the
arithmetic and selected combinatorial statements. In the full supplement run
python3 -B audit_inputs.py to compare the Lean literals with the replay inputs.
The accompanying data originate in part from the BPZ and Tandon releases.
