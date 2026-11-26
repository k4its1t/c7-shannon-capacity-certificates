Inan700 · Lean 4.8.0 · no external Lean dependencies

Run from this directory:
  lake build
  lake env lean Audit.lean

Certificate.lean checks the five-coordinate gadget and all modified rectangle books
from the explicit atoms and encoded words in BookData.lean. It recomputes the
neighborhood flags, then the five (j,q) pairs and terminal sizes. The theorems
strictly_better and strict_root_interval verify comparison to Inan's deposited
700-coordinate integer and the exact decimal enclosure. Large finite computations
use native_decide. The base inputs jp, x10, j15 are upstream geometric certificates.
The full supplement has an additional graph-level Python replay. The published
Gao, Tandon and BPZ product theorems give the graph interpretation of the counts.

Data attribution: Emirhan Inan, https://doi.org/10.5281/zenodo.24517880 (CC BY 4.0);
base data and BPZ rules by Buys, Polak and Zuiddam (Apache 2.0). The coordinate
replacements, compressed rectangle words and verification code were prepared for
the accompanying research note. The bundled license texts apply to upstream data.
