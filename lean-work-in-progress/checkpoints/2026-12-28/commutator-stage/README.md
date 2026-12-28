# Lean commutator and Gram catalog update — 28 December 2026

**Author:** Xiuzhi Yang

**Status:** AI-assisted partial formalization; the full five-dimensional Chern conjecture has not been formally verified or peer reviewed. The mathematical manuscript and all previous checkpoints are unchanged.

This incremental source checkpoint extends commit [3b95f63](https://github.com/HandsomeSteven666/chern-conjecture-dimension-five/commit/3b95f63f67afe49a81f0215d6838ecddafcc3c5d). It contains **118 newly checked Lean source modules** in five source-only volumes. Another seven checked modules are byte-identical to earlier public material and are not duplicated. The exact dependency closure of this release comprises 851 modules, of which 733 are supplied by the preceding nine public source archives. Development checks used Lean 4.19.0, `--trust=0`, and Mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The new endpoints' axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`. The assembled release has not yet undergone a fresh end-to-end replay.

## Verified scope

- **153/153** original normalized graph rows of the selected Comm3 source topology have checked local-to-global integral-zero results. The final nine original row identifiers are 3362, 3369, 3416, 3436, 3499, 3541, 3560, 3724 and 3761. This is only one selected topology, not all 297,661 retained relation rows or all 37,846 retained low rows in the original central construction.
- **B13 and B14:** each has **144/144** original cell-specific weighted-column checks and **10/10** subgroup joint theorems. The earlier B00–B12 checked groups remain unchanged. The current increment concludes the final AP4/AP8 subgroups for B13, and all ten B14 subgroups. The exact AP4 and AP8 cross-batch packed integral-zero joints also pass.
- **22/22 original Gram projector coefficient blocks:** their positive integer convolution identities are checked. For the remaining five rank-five blocks, explicit signed double-coset representatives, left/right equivariance, and complete word covers of all 120 permutations are checked; all five concrete identities are established by the Lean kernel.
- The combined actual original Gram weight catalog has verified exact rank, row counts and integer weights, with a theorem that its finite trace is nonnegative for supplied real factor matrices and appropriate tensor functions. The original catalog data are provided as `original-catalog.json.gz`.
- The central exclusion theorem uses the existing ten exact negative sign-cell certificates and a coefficient-based residual bound. It remains conditional on the actual factor/tensor data, full pointwise Gram/source/residual identity, all required source integral-zero relations, and the concrete residual coefficient budgets. Those hypotheses are not established by the catalog weight checks.

The complete central certificate, actual manifold linkage and exclusion of all remaining cases with (S>5) are outstanding. These verified statements are not a percentage of the original conjecture, and this checkpoint is not a full formal proof.

## Replay

Download the nine prior public ZIPs listed in `ORIGINAL_DATA_PROVENANCE.json` from the repository's [24 December](../../2026-12-24/), [25 December](../../2026-12-25/), [26 December](../../2026-12-26/), and [27 December](../../2026-12-27/) checkpoints, and place them in one directory. Save the five new volumes, original catalog, manifest, and replay script together.

Python 3, a shell, Git, Lean's elan toolchain manager, and sufficient disk/memory are needed. Validate the downloaded inputs and prepare the exact selected source closure before compiling:

```sh
python3 replay.py /path/to/earlier-source-zips --prepare-only
python3 replay.py /path/to/earlier-source-zips
```

The first command checks archive and individual module hashes without invoking Lean. The second installs the pinned Mathlib dependency, prepares a fresh work directory, and compiles the selected dependency closure one module at a time with `--trust=0`. Inspect the emitted axiom reports and `verified-entrypoints.txt`. The source archives contain no compiled caches, development logs, private paths or unchecked drafts.

## Source volumes

| Volume | New modules | SHA-256 |
|---|---:|---|
| [1](chern5-lean-commutator-increment-20261228-v01.zip) | 80 | `f451e05e83bff6528e564b7f583f99314db590e260d6c415dd65e5d1a4ad1682` |
| [2](chern5-lean-commutator-increment-20261228-v02.zip) | 3 | `c56fe2eaa2597020bde3e94e8da36ffeabe5439bd1bdca35fda497881149dddd` |
| [3](chern5-lean-commutator-increment-20261228-v03.zip) | 11 | `c8b148bc89f6aef67fb610050e5928a1ba7c34a004d178d5fea429ae4de72b7e` |
| [4](chern5-lean-commutator-increment-20261228-v04.zip) | 7 | `5748c65a9d3f46296040af405e40dd16ba0e7f9361212e23cf7c1071db8f2487` |
| [5](chern5-lean-commutator-increment-20261228-v05.zip) | 17 | `dc2559a66f741d689a3a1f38d6fc59c3fb4f3af69bb35f6c95486a49cb0d2b6c` |

See `ARCHIVES.sha256` for file hashes, and `ORIGINAL_DATA_PROVENANCE.json` for the exact source dependency and input provenance.
