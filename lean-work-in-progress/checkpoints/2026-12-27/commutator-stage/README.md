# Lean commutator stage update: through B13 (27 December 2026)

Author: Xiuzhi Yang

Status: partial formalization, work in progress. AI-assisted. Not a machine-checked proof of the full five-dimensional strong Chern conjecture; not peer reviewed.

This incremental source checkpoint extends the preceding public commit `e3a0f15ee9ca8a2ad664d37ebdd70900e64b5445`. It comprises **962 additional Lean modules**, in five source-only ZIP volumes, comprising the exact project-source dependency closure of 13 checked entrypoints not already included in the three earlier commutator archives. Byte-identical prior modules are not duplicated; all new modules have successful development checks, and the selected entrypoints were compiled with Lean 4.19.0, `--trust=0`, and Mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The assembled release has not yet undergone a fresh end-to-end clean replay.

## Verified scope

- **144 of 153** original source rows of the selected commutator topology have exact original graph-dictionary and actual global integral-zero theorems.
- Thirteen batches, B00–B12, each have an actual checked joint theorem for all 144 original cell-specific weighted columns. B09–B12 group completion is new in this release.
- B13 has all ten original source rows; its checked shared weighted table contains 413 exact graph keys and 837 nonzero source coefficients. **116 of 144** individual original weighted columns and **8 of 10** subgroup joint theorems are checked. Its eight completed subgroups are a00, a110, a40, a50, a60, a75, a90, and ap10; ap4 F00 is individually checked. The remaining 28 columns (ap4 F01–14 and ap8 F00–13), their two subgroup joints, and the final B13 combined theorem remain to be checked.
- The selected entrypoints depend on no axioms beyond `propext`, `Classical.choice`, and `Quot.sound`. The source-only archives exclude compiled caches, development logs, and unverified drafts.

The nine remaining original rows, remaining commutator topologies, full central Gram coefficient equality and its geometric linkage to exclusion of S > 5 remain incomplete. These are precise checked subfamilies, not a percentage of the full conjecture. The earlier endpoint and near-gap results remain available under their exact hypotheses.

## Replay

Save all five volumes next to this README and the replay script. Download the three earlier commutator archives (24, 25, and 26 December), then run:

```sh
bash replay-increment.sh /path/to/chern5-lean-commutator-stage-20261224.zip \
    /path/to/chern5-lean-commutator-delta-20261225.zip \
    /path/to/chern5-lean-commutator-increment-20261226.zip
```

The script validates archive and member SHA-256 values, replays the earlier pinned source base, then builds each numbered volume in exact dependency order. It uses a fresh temporary work directory and never overwrites existing modules. A sufficiently provisioned machine is recommended. Read `ORIGINAL_DATA_PROVENANCE.json` and `verified-entrypoints.txt` for exact row identifiers, input hashes and theorem entrypoints.

## Source volumes (apply in order)

| Volume | Modules | SHA-256 |
|---|---:|---|
| [1](chern5-lean-commutator-increment-20261227-v01.zip) | 200 | `a990525455626d772d0f01ee282233e6385636638743674ced94dea609b018e9` |
| [2](chern5-lean-commutator-increment-20261227-v02.zip) | 200 | `c5743ab2372aeb870c11c9570c1c40a3a58d5ef86341dedb5f20d3a838007247` |
| [3](chern5-lean-commutator-increment-20261227-v03.zip) | 200 | `d0c43c276e1ceb792dd4cc11afeefdf4e1ee75673a16924a3cef8d9ca126377e` |
| [4](chern5-lean-commutator-increment-20261227-v04.zip) | 200 | `be93c9b5d77290a6818dbec1f3fdf5e8e809958cc2801f782d2af1621d19c9f7` |
| [5](chern5-lean-commutator-increment-20261227-v05.zip) | 162 | `adf38931d01eb86d993229c7a8e0472c02c7be4ada1e0a175c353590f07eb1b1` |

The manuscript and preceding checkpoints are unchanged.
