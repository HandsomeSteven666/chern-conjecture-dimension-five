# Five-dimensional spherical Chern conjecture: Lean work in progress

**Incomplete formalization.** This directory is a rolling source-recovery checkpoint, not a complete Lean project, and not a formal proof of the manuscript. Some earlier dependency sources were lost during a workspace failure; the restored sources have not yet been replayed together. No claim is made that the original conjecture has been verified.

Target: a smooth compact connected minimal five-dimensional hypersurface immersion in the unit six-sphere, with constant squared norm S of the second fundamental form. The intended conclusion is S=0 or S=5 and the corresponding equator or Clifford-product image with finite covering.

Before the workspace failure, isolated actual-geometric Lean checks reached the partial gap S=0 or S=5 or S>500/99, local and integrated high-graph norm bounds, exact sign/trace reductions, and a representative 54-by-54 Gram source group. They did not establish the full central/outer Gram certificate or final geometric classification. The surviving/reconstructed source fragments below must be rechecked with all dependencies; earlier successful isolated checks do not certify these restored bytes. The packed-graph implementation is experimental and was not yet verified.

Lean toolchain target: v4.19.0 with Mathlib v4.19.0. The original manuscript and reproduction archive in this repository remain unchanged. This work-in-progress folder will be updated as missing dependencies are restored and verified. No historical private runtime logs or credentials are included.

## Source recovery update

The rolling checkpoint now includes the reconstructed raw tensor graph incidence and dimension-free Frobenius loop bound; a representative Gram group's source pairing, canonical graph relabeling, exact sparse coefficient assembly, and source input generation. To reproduce this specific data extraction, run `python generate_packet4.py /path/to/Chern5_reproducibility.zip` from this folder. It verifies the original archive SHA-256 before reading its catalog and integer base factors. The regenerated data contain 54 left and 54 projected right source rows, 22 distinct mapped keys on each side, 253 sparse coefficients and 167 canonical coefficients. This is one topology group of one catalog block and one projection term, not the complete certificate. The generated data and restored Lean proofs still require a fresh build once their missing dependencies have been restored.

## Independently replayed arithmetic slice

The regenerated representative integer coefficient certificate and its generic correctness bridge were recompiled under Lean v4.19.0 with the matching Mathlib library. The following restored modules passed: `SparseIntKernel`, `MixedRadixKernel`, `GramRadixPacket4Data`, `GramRadixPacket4Fast`, `SparseIntSound`, `MixedRadixSound`, `GramPacket4CanonicalData`, `GramPacket4Arithmetic`. The theorems `checkedFast` and `canonicalArithmeticCheck` depend on no axioms; `regenerated_packet_arithmetic` and `regenerated_canonical_arithmetic` use only Lean's usual three axioms (propositional extensionality, classical choice, quotient soundness). This certifies this integer source group and its exact arbitrary-key evaluation equality, not the complete geometric conjecture. A fresh standalone replay requires only the listed dependencies in their import order, using Lean 4.19.0 and Mathlib 4.19.0. The remainder of the restored geometry modules continues to await reconstruction and verification.

## Base graph and sign-parity replay

Fresh Lean v4.19.0 replays also passed `Moments`, `TensorContract`, `SymFourth`, `GraphSemantics`, `GraphComponents`, `RawGraph`, `HighGraphDataCheck`, `HighGraphSign`, `PackedHighGraphKernel`, and `PackedHighGraphSound`. The actual original graph archive rows 1024 through 2047 (zero-based) were replayed directly and with strict reversible natural-number packing, each in 64 groups of 16 and all without axioms at the computation level. Direct replay took 24.23 seconds versus 74.11 seconds for packing; the direct representation will be retained. This changes the earlier experimental packing status: its representative sample now passed but it is slower. It does not demonstrate the full 108337-row verification or any geometric identity expansion. The original global conjecture remains unverified.

## Representative full contraction semantics revalidated

The modules `CollapsePower`, `OpenEinsteinTopology`, `TopologyPathWitness`, `GramRadixPacket4TopologyWitness`, `GramPacket4SourceRows`, `TraceProduct`, `GramPacket4Semantic`, `GramPacket4EndToEnd`, `GramPacket4Canonical` and `GramPacket4CanonicalOutput` all passed new Lean v4.19.0 replay. The genuine Einstein contraction is collapsed using edge equalities, path witnesses and an equivalence of valid assignments. The checked actual representative 54-by-54 source group is connected to its original open-index tensor inner product, then exact sparse arithmetic and canonical graph output. `source_canonical_output` uses only the three standard Lean axioms (propext, Classical.choice, Quot.sound); `canonicalResultCheck` has none. This is one original catalog and projection group, not all Gram blocks. The global analytic and geometric theorem remains unverified.

## Additional analytic and actual row-replay checks

The modules `GraphBounds`, `ResidualBounds`, `SlotEnumeration`, `GraphEncoding`, `NearMean`, `HighMeanBound`, and `HighRawDataBridge` passed fresh Lean replay using only the standard axioms. In particular `low_graph_bound` and `low_residual_bound` prove the actual finite tensor contraction and residual bound, while `high_monomial_mean` proves the high-order integrated bound given explicit probability and square-norm hypotheses. The geometric verification of those hypotheses has not yet been restored. Actual graph rows 0 through 5119 of the original archive have now passed the direct structural and parity checks, 320 groups with no axioms in the computational equalities. Reproduce each range with `python generate_high_graphs.py /path/to/Chern5_reproducibility.zip --mode direct --start INDEX --count 1024 --output Sample.lean`, taking INDEX in {0,1024,2048,3072,4096}, and run Lean on the generated file with the recovered imports. `highRowRaw_valence` and `highRowRaw_sign` link these predicates to true graph valence and sign. The remaining 103217 rows and the full geometric theorem remain to be revalidated.

## Near-endpoint analysis and five-dimensional metric foundations

Fresh replay passed `NearScalar`, `NearDefect`, `Peng`, `PengSum`, `NearTensorAlgebra`, `GenericCoordinateFlux`, `GenericPiFluxIntegral`, `GenericCompactDivergence`, `ChartDensityTransform`, `MeasuredAtlas`, `MeasuredChartCellIntegral`, `AtlasIntegralGlue`, `GlobalAtlasMeasure`, `ImmersionMetric`, `ActualMeasuredChart`, `AmbientSphere`, `ImmersionMetricPositive`, and `ImmersionMetricChange`. The finite near-endpoint contradiction, exact Peng symbol weighted sums, defect maximum and trace identity use actual finite tensor values with explicit hypotheses. The generic atlas and flux code was adapted from the author's related photon-surface formalization and earlier Chern-five coordinate integration proof. These modules verify Euclidean compactly supported derivative integrals, Jacobian measure change, chart measure gluing, the actual immersion metric positive determinant, actual local sphere derivatives and metric pullback. The complete compact-manifold geometric integral identities have not yet been restored. The near-endpoint theorem for the actual immersion and the full original conjecture have not yet been revalidated.

Direct structural/sign replay now covers original rows 0 through 13311 (832 groups of 16, no axioms in the computational equalities). This updates the earlier 5120-row count; 95025 further rows and the global identities still remain.

## Genuine atlas volume and probability measure

`ActualAtlasMetric`, `ActualAtlasVolume`, `ActualCompactPartition`, `ActualDensityContinuity`, `ActualCompactChartIntegral`, `ActualAtlasFinite`, and `ActualMeanVolume` passed fresh Lean v4.19.0 replay. A genuine Mathlib smooth manifold atlas gives the actual immersed Gram metric and compatible volume on overlaps. The finite smooth subordinate partition is derived from compactness, and the resulting global volume is positive and finite on a nonempty compact immersed manifold. `atlasMeanMeasure_probability` then establishes a true probability measure by normalization. All reported theorems use only standard axioms. The actual covariant divergence and tensor integral identities remain to be reconstructed; no original Chern conjecture claim is made.

## Current commutator source checkpoint (27 December 2026)

[Verified incremental source volumes and replay instructions](checkpoints/2026-12-27/commutator-stage/README.md). The latest checkpoint contains 962 new checked source modules: 144/153 original source rows of one commutator topology, B00–B12 complete original weighted-column joints, and B13 116/144 individually checked weighted columns with 8/10 subgroup joints. The full conjecture, remaining central certificate and geometric exclusion of S > 5 remain unclosed.

## Current commutator and Gram catalog checkpoint (28 December 2026)

[Verified incremental source volumes and replay instructions](checkpoints/2026-12-28/commutator-stage/README.md). The 28 December increment adds 118 previously unpublished, checked Lean source modules. The selected Comm3 topology has 153/153 source-row integral-zero results; B13 and B14 each have 144/144 weighted columns and ten subgroup joints. All 22 original Gram projector coefficient identities are checked, together with a trace nonnegativity theorem for the original weight catalog and supplied factor/tensor data. The actual pointwise Gram/source/residual linkage, residual budgets, remaining source topologies and full Chern conjecture are not yet verified.


## Actual rank-two and central-cell geometry checkpoint (30 December 2026)

[Verified incremental source volumes and replay instructions](checkpoints/2026-12-30/central-geometry-stage/README.md). This checkpoint adds 1,439 verified source modules, 2,172/2,415 integrated original rank-two certificate rows, the actual base03 partial Gram trace identity, and 45 original B00/B13/B14 central-cell zero-mean columns connected to the named conditional a60 manifold theorem. The remaining source families, literal pointwise identity and residual bounds are still pending. The full conjecture remains unverified.


## Actual 75-column central-cell geometry checkpoint (31 December 2026)

[Verified incremental source and replay instructions](checkpoints/2026-12-31/central-geometry-stage/README.md). This increment adds 80 verified Lean source modules and connects 75 distinct original B00/B01/B02/B13/B14 merged zero-mean columns to the named conditional a60 manifold theorem. The original rank-two source bank is unchanged at 2,172/2,415. Remaining B03–B12 and four prefix source identifiers, the actual local coefficient identity and residual conditions are not fully instantiated. The complete spherical Chern conjecture remains unverified.
