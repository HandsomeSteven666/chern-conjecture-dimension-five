# Lean stage update: B03–B05 original commutator sources

Author: Xiuzhi Yang

Status: partial formalization, work in progress. AI-assisted. Not a machine-checked proof of the full five-dimensional strong Chern conjecture; not peer reviewed.

This source-only incremental archive extends the previous checked commutator stage at commit ce12d829adcfe766e34cb0ea3f997c241d8f2e8a. It contains 616 additional Lean modules forming the exact transitive project-source dependency closure of 171 newly selected checked entry modules, excluding modules byte-identical to the previous archive. The modules were checked in the working development with Lean 4.19.0 and Mathlib commit c44e0c8ee63ca166450922a373c7409c5d26b00b. The incremental packaged layout has not yet undergone a fresh clean replay.

## Verified scope

- The previous endpoint classification under the explicitly represented geometric hypotheses and near-gap exclusion for 5 < S <= 500/99 are retained in the previous stage.
- 64 of the 153 original source rows of one commutator topology have exact original graph-dictionary and actual global integral-zero theorems. This is not all commutator families or all central certificates.
- Five disjoint ten-row subsets B00–B04 each have a checked joint theorem for all 144 cell-specific weighted original columns, with actual integer/graph-dictionary equality and integral zero. B03 and B04 are new in this update.
- B05 has all ten original source rows, a verified arbitrary-integer weighted mean-zero identity, a checked shared table of 349 exact graph keys and 713 nonzero basis entries, and 139 of its 144 original weighted columns individually verified. Five ap8 columns and the B05 subgroup and final joint statements are not included.
- The accepted Lean theorems use no axioms beyond propext, Classical.choice and Quot.sound. No compiled caches, private logs, incomplete draft modules, external oracle or unchecked hash equalities are included.

The complete central normalized source relation, remaining commutator topologies, central Gram coefficient equality and their linkage to the global exclusion of S > 5 remain incomplete. These counts are not an estimate of global conjecture completion.

## Replay

Download the previous source-only ZIP from the prior checkpoint, extract this incremental ZIP, and run:

```sh
bash replay-delta.sh /absolute/path/chern5-lean-commutator-stage-20261224.zip
```

The script verifies this archive's member checksums and the pinned previous archive SHA-256, replays the previous source stage using its pinned Lean/Mathlib setup, then adds only the new modules without overwriting previous sources and replays them in topological dependency order with one Lean worker. The previous source archive is required. A sufficiently provisioned machine is recommended. The exact Lean theorem statements and hypotheses are authoritative. The prior manuscript and earlier checkpoint remain unchanged.

## Download

[Incremental source-only ZIP](chern5-lean-commutator-delta-20261225.zip), SHA-256: `45da802ffb0cb5816eb41d7dfc7ed63dee87d2c2905fef666acf55e0b7ad5ea0`.
