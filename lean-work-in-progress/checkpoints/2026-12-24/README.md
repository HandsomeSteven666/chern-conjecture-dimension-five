# Lean formalization stage: five-dimensional spherical hypersurfaces

**Author:** Xiuzhi Yang  
**Status:** Partial, AI-assisted formalization. The full strong Chern conjecture is **not** established in this archive.

This source-only stage snapshot accompanies the mathematical manuscript in the repository. The selected modules and their transitive project imports were checked with Lean 4.19.0 and Mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The recorded main theorem checks used only standard Lean axioms (propext, Classical.choice, Quot.sound). The archive contains 1005 project source modules, a topological replay order and integrity hashes. It contains no compiled objects, private logs, credentials or unverified draft files. A fresh independent replay of this packaged layout has not yet been performed.

## Verified scope

- `EndpointGeometricClassification`: for the stated compact, connected smooth minimal spherical immersion with constant squared second fundamental form, the S = 0 endpoint has equator image and finite covering, and the S = 5 endpoint has a Clifford-product image and finite covering, with multiplicities 1 and 4 or 2 and 3.
- `ActualNearGap`: the actual near-gap exclusion for 5 < S <= 500/99, with its stated geometric hypotheses; the corresponding alternative is S = 0, S = 5, or S > 500/99.
- `ActualHighRowGlobalMean`: actual geometric integrated high-order tensor bounds and related row identities, with the hypotheses explicitly represented in the sources.
- `OuterCell00Assembly` through `OuterCell12Assembly`: thirteen numerical sign/coverage certificates for 9,624 active original coefficient columns. `OuterResidualMassC0Assembly` and `OuterResidualMassC1Assembly` check the two low outer residual absolute mass bounds. `CentralHornerActualSign` checks the central sign summary polynomials. These arithmetic statements are **not** a verification of the complete geometric residual identity.
- `WeightedD8Row02139FullInput`, `WeightedD8Row02141FullInput`, `WeightedD8Row00539FullInput`, and `WeightedD8Row06555CanonicalInput`: four actual grouped divergence families of 2,134, 1,184, 1,060 and 1,150 input rows, respectively. Each group has a global integral-zero theorem on the stated actual geometry for arbitrary integer weights. The last group has explicit checked original-to-representative vertex and edge permutations and matching original trace/power/position data in its alignment modules.
- `WeightedD8Row02139Batch0000Pack4Sound`, `...Pack8C05Sound`, `...Pack2C13Sound`: exact weighted *raw* graph dictionary equality for the first eight selected source rows in all fourteen original coefficient columns. The no-carry signed packing checks are exact. `ColumnNormalizedGraph` and `GraphColumnEqualityCheck` provide reusable proved normalization and exact sparse-column equality semantics.

## What remains

The complete original normalized source relation dictionary, the complete Gram/tensor coefficient equality, its linkage to the full central geometric residual, the exclusion of every remaining S > 5 case, and complete example construction have not been established by this Lean stage. The four source groups and arithmetic sign checks are not substitutes for these missing steps. No claim of a machine-checked proof of the full conjecture is made. This is not peer reviewed.

## Replay

Use Lean 4.19.0. Extract the archive, enter its `lean-work-in-progress` directory and run:

```sh
bash replay.sh
```

The script verifies the source hashes, obtains the pinned Mathlib dependencies, and compiles the project modules in dependency order with one Lean worker. It requires a working Lean/Elan/Lake installation and enough disk and memory for Mathlib and all compiled objects. If a Mathlib cache is unavailable, its imported dependencies must first be built with Lake. `mathlib-imports.txt` lists the imported Mathlib modules. Exact source imports, definitions and theorem statements are authoritative; the descriptions above are summaries only.

## Source archive

[Download source ZIP](chern5-lean-stage-20261224.zip). SHA-256: `73f29e8d54897690d2ee5aeb6aa893f77d0d3032d5e5913206ed8cfb2c4a728b`.
