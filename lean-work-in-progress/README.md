# Five-dimensional spherical Chern conjecture: Lean work in progress

**Incomplete formalization.** This directory is a rolling source-recovery checkpoint, not a complete Lean project, and not a formal proof of the manuscript. Some earlier dependency sources were lost during a workspace failure; the restored sources have not yet been replayed together. No claim is made that the original conjecture has been verified.

Target: a smooth compact connected minimal five-dimensional hypersurface immersion in the unit six-sphere, with constant squared norm S of the second fundamental form. The intended conclusion is S=0 or S=5 and the corresponding equator or Clifford-product image with finite covering.

Before the workspace failure, isolated actual-geometric Lean checks reached the partial gap S=0 or S=5 or S>500/99, local and integrated high-graph norm bounds, exact sign/trace reductions, and a representative 54-by-54 Gram source group. They did not establish the full central/outer Gram certificate or final geometric classification. The surviving/reconstructed source fragments below must be rechecked with all dependencies; earlier successful isolated checks do not certify these restored bytes. The packed-graph implementation is experimental and was not yet verified.

Lean toolchain target: v4.19.0 with Mathlib v4.19.0. The original manuscript and reproduction archive in this repository remain unchanged. This work-in-progress folder will be updated as missing dependencies are restored and verified. No historical private runtime logs or credentials are included.
