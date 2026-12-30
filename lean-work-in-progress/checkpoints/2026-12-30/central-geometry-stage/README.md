# Lean rank-two certificate and actual central-cell geometry checkpoint — 30 December 2026

**Author:** Xiuzhi Yang  
**Status:** AI-assisted incomplete formalization. This is not a proof of the full five-dimensional spherical Chern conjecture, and the mathematical manuscript is unchanged.

This source-only checkpoint extends commit [8c9ffd1](https://github.com/HandsomeSteven666/chern-conjecture-dimension-five/commit/8c9ffd1fa37e939ccb52fc64bd579aca83246b7c). It adds **1,439 checked Lean modules** in thirteen incremental source volumes. The replay manifest specifies the 851 preceding source modules and the 1,439 new modules, for 2,290 total. The development checks used Lean 4.19.0, `--trust=0`, and Mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The named main endpoints were checked in the development environment with only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. The assembled public release has **not** yet undergone a fresh end-to-end replay.

## Actual verified scope

1. **Original rank-two tensor certificate:** 2,172 of 2,415 selected original lower-triangular rank-two source rows are integrated through exact raw, signed-weighted, grouped and merged evaluation equalities. The checked entrypoints are `ChernFive.actualRankTwoPartial2172Source` and `ChernFive.actualRankTwoPartial2172Coverage`. This is a certificate-bank count, not a percentage of the conjecture.
2. **Original base Gram trace:** `ChernFive.actualBaseGram03_partial2172` relates the actual base Gram trace to the verified partial bank and the explicit unprocessed tail. The remaining 243 selected rows are not omitted or treated as zero.
3. **Actual central cell a60:** For the original B00, B13 and B14 families, 45 literal source-coefficient columns have genuine zero global mean over the normalized immersed-manifold measure under the stated geometric hypotheses. The B00 coefficient dictionary, normalized source equality, geometric mean, and arbitrary real weighted-polynomial mean use the original historical normalized source rows. The combined conditional theorem is `ChernFive.actualCentralA60_exclusion_with_actual_B00_B13_B14`. It uses the actual principal chart, actual manifold probability measure, original weight specifications, and the verified negative central sign certificate on the stated cell, with parameter interval 37/800 ≤ b ≤ 237/5000. It still requires the supplied factor and graph data, pointwise source/Gram/residual identity, remaining source mean and residual coefficient bounds. These hypotheses have not all been instantiated.
4. **Pending:** the B01 historical row sources and 150 literal alpha coefficients were recovered and cross-checked against the historical F00–F14 sources. A new live import/geometry replay did not finish within its time limit, so **no new B01 geometric endpoint is claimed** and the pending candidate is excluded from the source-only release. B01–B12 and the four earlier source identifiers 3, 31, 32 and 103 must be explicitly connected to the actual cell identity; the final Gram/residual positivity and full manifold exclusion remain open. The earlier commutator certificates in the preceding release are unchanged; the present issue is their concrete central-cell binding.

The full original conjecture remains unverified. No claim of peer review or an unconditional five-dimensional proof is made.

## Replay

Collect the fourteen preceding source ZIPs listed in `SOURCE_PROVENANCE.json` from the repository's [24 December](../../2026-12-24/), [25 December](../../2026-12-25/), [26 December](../../2026-12-26/), [27 December](../../2026-12-27/), and [28 December](../../2026-12-28/) checkpoint folders into one baseline directory. Save the thirteen new volumes and this manifest/script together. Python 3, Git, Lean's elan manager and sufficient disk/memory are required.

```sh
python3 replay.py /path/to/preceding-source-zips --prepare-only
python3 replay.py /path/to/preceding-source-zips
```

The first command validates archive and individual source hashes and prepares a temporary source tree without invoking Lean. The second retrieves the pinned Mathlib dependency and builds the exact selected dependency order with `--trust=0`. Inspect `verified-entrypoints.txt` and the emitted axiom reports. This checkpoint contains no compiled caches, development logs, private paths, credentials or unchecked draft modules.

## Source volumes

| Volume | Modules | SHA-256 |
|---|---:|---|
| [chern5-lean-increment-20261230-v01.zip](chern5-lean-increment-20261230-v01.zip) | 124 | `cd085e693de6fc742dab71a233089eefe4338e7539227a57a07dc46750a7d24e` |
| [chern5-lean-increment-20261230-v02.zip](chern5-lean-increment-20261230-v02.zip) | 146 | `55842197a8a1fed6a3524cb4a8da6dc2e4bfa3b14491d8fbfd237c10691e03bd` |
| [chern5-lean-increment-20261230-v03.zip](chern5-lean-increment-20261230-v03.zip) | 117 | `b80ae72024c3cca38678ef8308330aa0c3afaf739b3083c92b93a9f34d9f7432` |
| [chern5-lean-increment-20261230-v04.zip](chern5-lean-increment-20261230-v04.zip) | 131 | `ba2bea65f878fc0d58a2d2b30f5615e917df8174181e151c748438bd100ae1a3` |
| [chern5-lean-increment-20261230-v05.zip](chern5-lean-increment-20261230-v05.zip) | 118 | `81a759c8b65d60c61fe1144248035297da55b80fb567b86a8c03c84bc856ad8a` |
| [chern5-lean-increment-20261230-v06.zip](chern5-lean-increment-20261230-v06.zip) | 43 | `d082e421696f7dc7a096a20644029c5c380655cae33fb4ea761f601cb0835579` |
| [chern5-lean-increment-20261230-v07.zip](chern5-lean-increment-20261230-v07.zip) | 13 | `faeb02b2527fa776cf4e82145ed5e8aac6a30988869cc768b75ac20dfd0afb5e` |
| [chern5-lean-increment-20261230-v08.zip](chern5-lean-increment-20261230-v08.zip) | 72 | `e012683fcb08575e0c5ab43cc1ce81931ca028e545dc5ed64a3709cccc25aafe` |
| [chern5-lean-increment-20261230-v09.zip](chern5-lean-increment-20261230-v09.zip) | 133 | `af6525b9ee26413e7ff437d54e01db812c1cfa4984908131d59c0ce00b36c8a4` |
| [chern5-lean-increment-20261230-v10.zip](chern5-lean-increment-20261230-v10.zip) | 176 | `e030be486860b03048aca1f0fd659090b34e98ba4b9fe929d2f9f6c5cb44217f` |
| [chern5-lean-increment-20261230-v11.zip](chern5-lean-increment-20261230-v11.zip) | 170 | `4abcb91cdc8714990e79d5a13a3a3c5841d352f62be90d6ab2b5ae3463775044` |
| [chern5-lean-increment-20261230-v12.zip](chern5-lean-increment-20261230-v12.zip) | 178 | `60048b8c47858831d7455c2c2227cf17f28b175fc0e44f95407c6b168963883f` |
| [chern5-lean-increment-20261230-v13.zip](chern5-lean-increment-20261230-v13.zip) | 18 | `10e413f1ac68d29203ddc51464fba74585791e913240151d954f50ff0c375d4e` |
