import ActualAtlasFinite
open Set Filter MeasureTheory
open scoped BigOperators Topology ContDiff ENNReal Manifold
namespace ChernFive
noncomputable section
variable {M H : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace Coord5 M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,Coord5) ∞ M] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
def atlasMeanMeasure (_m : M) (ρ : SmoothPartitionOfUnity M 𝓘(ℝ,Coord5) M univ) (J : Finset M) (F : M→H) : Measure M :=
  (actualAtlasMeasure F ρ J univ)⁻¹ • actualAtlasMeasure F ρ J
theorem atlasMeanMeasure_probability (m : M) (ρ : SmoothPartitionOfUnity M 𝓘(ℝ,Coord5) M univ) (J : Finset M)
    (hρ : ρ.IsSubordinate (fun i=>(chartAt Coord5 i).source)) (hsum : ∀ x,∑ i∈J,ρ i x=1) (F : M→H)
    (hF:ContMDiff 𝓘(ℝ,Coord5) 𝓘(ℝ,H) ∞ F)
    (hImm:∀ a y,y∈(chartAt Coord5 a).target→Function.Injective (fderiv ℝ (chartImmersion F a) y)) : IsProbabilityMeasure (atlasMeanMeasure m ρ J F) := by
  letI : Nonempty M := ⟨m⟩
  letI := actualAtlas_finite F hF ρ J hρ
  have hpos := actualAtlas_positive F hF hImm ρ J hρ hsum
  constructor
  unfold atlasMeanMeasure
  rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hpos (measure_ne_top _ _)]
#print axioms atlasMeanMeasure_probability
end
end ChernFive
