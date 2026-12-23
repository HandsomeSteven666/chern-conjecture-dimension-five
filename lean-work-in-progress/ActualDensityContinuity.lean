import ActualAtlasMetric
import AmbientSphere
import Mathlib.MeasureTheory.Function.LocallyIntegrable
open Set Filter MeasureTheory
open scoped BigOperators Matrix Topology ContDiff Manifold RealInnerProductSpace
namespace ChernFive
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 300000
variable {M H : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace Coord5 M]
 [IsManifold 𝓘(ℝ,Coord5) ∞ M] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
 [FiniteDimensional ℝ H]
theorem density_continuousOn (F : M→H) (hF:ContMDiff 𝓘(ℝ,Coord5) 𝓘(ℝ,H) ∞ F) (a:M) :
  ContinuousOn (fun y=>volumeDensity (chartMetric (chartImmersion F a) y)) (chartAt Coord5 a).target := by
  let K:=chartImmersion F a
  let T:=(chartAt Coord5 a).target
  have hm (i j : Ix) : ContinuousOn (fun y=>chartMetric K y i j) T := by
    intro y hy
    have h := chartImmersion_smooth F hF a hy
    exact ((ambientD_smooth K y h i).continuousAt.inner (ambientD_smooth K y h j).continuousAt).continuousWithinAt
  have hd : ContinuousOn (fun y=>(chartMetric K y).det) T := by
    simp_rw [Matrix.det_apply']
    apply continuousOn_finset_sum
    intro σ _
    apply continuousOn_const.mul
    apply continuousOn_finset_prod
    intro i _
    exact hm _ _
  exact Real.continuous_sqrt.comp_continuousOn hd
#print axioms density_continuousOn
end
end ChernFive
