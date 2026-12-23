import ActualAtlasVolume
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Compactness.LocallyFinite
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff ENNReal Manifold
namespace ChernFive
noncomputable section
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace Coord5 M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,Coord5) ∞ M]
theorem actual_finite_partition : ∃ (ρ : SmoothPartitionOfUnity M 𝓘(ℝ,Coord5) M univ) (J : Finset M),
    ρ.IsSubordinate (fun i=>(chartAt Coord5 i).source) ∧ (∀ x,∑ i∈J,ρ i x=1) := by
  classical
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source 𝓘(ℝ,Coord5) M
  have hf := ρ.locallyFinite.finite_nonempty_of_compact
  let J := hf.toFinset
  refine ⟨ρ,J,hρ,?_⟩
  intro x
  rw [←ρ.sum_eq_one (mem_univ x)]
  symm
  apply finsum_eq_sum_of_support_subset
  intro i hi
  exact hf.mem_toFinset.mpr ⟨x,hi⟩
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
def actualAtlasMeasure (F : M→H) (ρ : SmoothPartitionOfUnity M 𝓘(ℝ,Coord5) M univ) (J : Finset M) : Measure M :=
    gluedAtlasMeasure (fun i : J=>actualChartMeasure F i.val) (fun i x=>ENNReal.ofReal (ρ i.val x))
theorem actualAtlasMeasure_restrict (F : M→H) (hF:ContMDiff 𝓘(ℝ,Coord5) 𝓘(ℝ,H) ∞ F)
    (hImm:∀ a y,y∈(chartAt Coord5 a).target→Function.Injective (fderiv ℝ (chartImmersion F a) y))
    (ρ : SmoothPartitionOfUnity M 𝓘(ℝ,Coord5) M univ) (J : Finset M)
    (hρ : ρ.IsSubordinate (fun i=>(chartAt Coord5 i).source)) (hsum : ∀ x,∑ i∈J,ρ i x=1) (a : J) :
    (actualAtlasMeasure F ρ J).restrict (chartAt Coord5 a.val).source=(actualChartMeasure F a.val).restrict (chartAt Coord5 a.val).source := by
  classical
  unfold actualAtlasMeasure
  apply gluedAtlasMeasure_restrict _ _ (fun i : J=>(chartAt Coord5 (i : M)).source)
  · intro i;exact (chartAt Coord5 (i:M)).open_source.measurableSet
  · intro i k;exact actualChartOverlap_measure F hF hImm i.val k.val
  · intro i;exact (ρ i.val).contMDiff.continuous.measurable.ennreal_ofReal
  · intro i x hx
    have hn : x∉Function.support (ρ i.val) := fun hw=>hx (hρ i.val (subset_tsupport (ρ i.val) hw))
    have hz : ρ i.val x=0 := by simpa [Function.support] using hn
    simp [hz]
  · intro x
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>ρ.nonneg i.val x)]
    rw [Finset.sum_coe_sort J (fun i=>ρ i x)]
    simp [hsum x]
#print axioms actual_finite_partition
#print axioms actualAtlasMeasure_restrict
end
end ChernFive
