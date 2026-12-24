# Lean stage update: original commutator sources

Author: Xiuzhi Yang

Status: partial formalization, not a machine-checked proof of the full five-dimensional strong Chern conjecture. AI-assisted. Not peer reviewed.

This source-only archive contains the complete transitive project-source closure of 40 verified entry modules (1162 Lean modules), checked in the working development with Lean 4.19.0 and Mathlib commit c44e0c8ee63ca166450922a373c7409c5d26b00b. It contains no compiled objects, private logs or unchecked drafts. A fresh clean replay of this packaged layout has not yet been performed.

## Verified selected scope

- The endpoint classification for S = 0 and S = 5 with the explicitly represented geometric hypotheses; the actual near-gap exclusion for 5 < S <= 500/99.
- 34 of the 153 actual original source rows of one commutator topology have end-to-end original graph-dictionary and actual global integral-zero theorems. This is not a count of all commutator or all central certificate rows.
- Three disjoint ten-row subsets B00, B01 and B02 each have a verified joint theorem for all 144 original weighted columns in their cell-specific domains. Their individual and combined original integer/graph dictionary equalities and actual integral-zero theorems are in the source. In particular, Comm3B00AllOriginalColumns, Comm3B01AllOriginalColumns and Comm3B02AllOriginalColumns contain the respective AllEq and AllGlobal statements.
- The four earlier individually checked original rows 3, 31, 32 and 103 are included; they are not being counted as additional complete 144-column batches.
- The B02 graph rewrite construction reuses already checked exact typed graph proofs from B00 and B01. Graph proof references and final exact original dictionaries are checked by Lean; no unverified hash equality or external oracle is used.

The complete central normalized source relation, all remaining commutator topologies, the central Gram coefficient equality and their linkage to the global exclusion of S > 5 remain incomplete. Numerical or partial source checks are not substitutes for these missing steps.

## Replay

Extract the ZIP. Install Lean/Elan and Lake and use the pinned toolchain. In the extracted directory run `bash replay.sh`. The script checks SHA-256 values, obtains the pinned Mathlib package/cache and checks the dependency closure in topological order using one Lean worker. If the Mathlib cache cannot be obtained, build the required Mathlib dependencies first using Lake. A sufficiently provisioned machine is required.

The exact Lean definitions and theorem hypotheses are authoritative. The selected verified entry points are in verified-entrypoints.txt. ORIGINAL_DATA_PROVENANCE.json records the original certificate archive hash, selected original row ordinals, cell-specific sizes and common integer denominator. The actual typed source data, integer coefficients and graph witnesses needed for kernel checking are embedded in the Lean modules themselves; the provenance file is descriptive and not trusted by the proof. The original research manuscript and prior stage snapshot remain unchanged.

## Download

[Source-only ZIP](chern5-lean-commutator-stage-20261224.zip) — SHA-256: `22bf407bdfd6df929721d912e5617bc72eb462f15b5e12ae2fa62ed418c273c4`.
