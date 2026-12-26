# Lean commutator stage update: B05–B09 (26 December 2026)

Author: Xiuzhi Yang

Status: partial formalization, work in progress. AI-assisted. Not a machine-checked proof of the full five-dimensional strong Chern conjecture; not peer reviewed.

This incremental source archive extends the previous public checkpoint at commit 14a618f03b080c2b77b350ebeb2402ed28dc811e. It contains 948 additional Lean modules forming the exact project-source dependency closure of 134 selected checked entrypoints, excluding byte-identical modules in the preceding source archives. The sources were checked during development using Lean 4.19.0 and Mathlib commit c44e0c8ee63ca166450922a373c7409c5d26b00b. A fresh clean replay of this assembled incremental package has not yet been performed.

## Verified scope

- The previous endpoint classification under its explicitly represented hypotheses, and near-gap exclusion for 5 < S <= 500/99, are retained in the earlier source checkpoint.
- 104 of the 153 original source rows of a single commutator topology now have exact original graph-dictionary and actual global integral-zero theorems. This is not the complete central certificate.
- Nine disjoint ten-row groups B00–B08 each have a checked joint theorem for all 144 cell-specific original weighted columns. B05–B08 are completed in this increment.
- B09 has all ten original source rows, the checked arbitrary-integer weighted basis and shared table of 587 exact graph keys and 1,256 nonzero entries, and 88/144 individual original weighted columns. The a75 joint theorem for its 13 columns has also been checked, with the original Fin 13 equality, validity and integral-zero statements. The remaining nine B09 cell-joint theorems and its final combined theorem have not been checked. In particular, the a60 individual columns are complete but their joint theorem remains outstanding.
- The included checked theorems use no axioms beyond propext, Classical.choice and Quot.sound. The archive contains neither compiled caches nor private logs or unfinished draft modules.

The complete central normalized source relation, remaining commutator topologies, central Gram coefficient equality and their linkage to the global exclusion of S > 5 remain incomplete. These counts describe specific checked subfamilies, not the overall completion percentage of the conjecture. Exact theorem statements and hypotheses are authoritative.

## Replay

Download the original 24 December source ZIP and the 25 December incremental source ZIP from the previous checkpoints. Unzip this new archive and run:

    bash replay-increment.sh /absolute/path/chern5-lean-commutator-stage-20261224.zip /absolute/path/chern5-lean-commutator-delta-20261225.zip

The script checks archive and member SHA-256 values, replays the preceding sources under the pinned Lean/Mathlib environment, and compiles the new sources in exact topological dependency order, without overwriting earlier modules. A sufficiently provisioned machine is recommended. Exact integer coefficients and graph certificates are embedded in the Lean sources; the provenance file records the original archive and weighted-input hashes.

The original manuscript and earlier checkpoints remain unchanged.

## Download

[Incremental source-only ZIP](chern5-lean-commutator-increment-20261226.zip), SHA-256: `1be78e80c76ad6faa12dc9a0ff25a6e60aed836ed826367507e172cb18dcddd1`.
