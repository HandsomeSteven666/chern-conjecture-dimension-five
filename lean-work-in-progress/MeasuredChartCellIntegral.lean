import MeasuredAtlas

open Set MeasureTheory Filter
open scoped ENNReal
namespace ChernFive
noncomputable section
set_option maxHeartbeats 45000
variable {M E:Type*} [MeasurableSpace M] [MeasurableSpace E]

-- The real induced chart area restricted to a genuine closed cell, with
-- the chart image of that cell as the exact coordinate integration set.
theorem inducedDensity_setIntegral (e:MeasuredChart M E) (μ:Measure E) (v:E→ℝ)
    (G:M→ℝ) (S:Set M) (hS:MeasurableSet S) (hSrc:S⊆e.source)
    (hG:Measurable G) (hv:∀ y,0≤v y)
    (hvm:AEMeasurable (fun y=>ENNReal.ofReal (v y)) (μ.restrict e.target)):
    (∫ z in S,G z ∂inducedDensityMeasure e μ v)=∫ y in e.toMap '' S,v y*G (e.invMap y)∂μ:=by
  have himg:e.toMap '' S=e.target∩e.invMap ⁻¹' S:=by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨e.map_source (hSrc hx),by simpa [e.left_inv (hSrc hx)] using hx⟩
    · rintro ⟨hy,hS'⟩
      exact ⟨e.invMap y,hS',e.right_inv hy⟩
  have hM:MeasurableSet (e.toMap '' S):=by rw [himg];exact e.target_meas.inter (e.inv_meas hS)
  rw [←integral_indicator hS,inducedDensity_integral e μ v (S.indicator G) (hG.indicator hS) hv hvm]
  rw [←integral_indicator e.target_meas,←integral_indicator hM]
  apply integral_congr_ae
  exact Eventually.of_forall fun y=>by
    by_cases hy:y∈e.target
    · by_cases hsy:e.invMap y∈S
      · rw [Set.indicator_of_mem hy,Set.indicator_of_mem hsy,Set.indicator_of_mem (show y∈e.toMap '' S from himg ▸ ⟨hy,hsy⟩)]
      · rw [Set.indicator_of_mem hy,Set.indicator_of_not_mem hsy,Set.indicator_of_not_mem (show y∉e.toMap '' S from fun h=>hsy (himg ▸ h).2)]
        simp
    · rw [Set.indicator_of_not_mem hy,Set.indicator_of_not_mem (show y∉e.toMap '' S from fun h=>hy (himg ▸ h).1)]

#print axioms inducedDensity_setIntegral
end
end ChernFive
