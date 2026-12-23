import AtlasIntegralGlue

open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
namespace ChernFive
noncomputable section
set_option maxHeartbeats 12000
variable {M J:Type*} [MeasurableSpace M] [Fintype J]

-- The intrinsic measure is globally assembled from compatible measures
-- on actual charts and a nonnegative subordinate partition of unity.
def gluedAtlasMeasure (μ:J→Measure M) (ρ:J→M→ℝ≥0∞):Measure M:=
  Measure.sum (fun i=>(μ i).withDensity (ρ i))

theorem gluedAtlasMeasure_restrict (μ:J→Measure M) (ρ:J→M→ℝ≥0∞) (U:J→Set M)
    (hU:∀ i,MeasurableSet (U i))
    (hOverlap:∀ i k,(μ i).restrict (U i∩U k)=(μ k).restrict (U i∩U k))
    (hρ:∀ i,Measurable (ρ i)) (hSupp:∀ i x,x∉U i→ρ i x=0)
    (hSum:∀ x,∑ i,ρ i x=1) (k:J):
    (gluedAtlasMeasure μ ρ).restrict (U k)=(μ k).restrict (U k):=by
  apply Measure.ext
  intro s hs
  rw [Measure.restrict_apply hs,Measure.restrict_apply hs]
  let S:=s∩U k
  have hS:MeasurableSet S:=hs.inter (hU k)
  change gluedAtlasMeasure μ ρ S=μ k S
  unfold gluedAtlasMeasure
  rw [Measure.sum_apply _ hS,tsum_fintype]
  simp_rw [withDensity_apply _ hS]
  have hlocal (i:J):(∫⁻ x in S,ρ i x ∂μ i)=(∫⁻ x in S,ρ i x ∂μ k):=by
    have hSi:MeasurableSet (S∩U i):=hS.inter (hU i)
    have hInd:(S∩U i).indicator (ρ i)=S.indicator (ρ i):=by
      funext x
      by_cases h:x∈S∩U i
      · rw [indicator_of_mem h,indicator_of_mem h.1]
      · by_cases hx:x∈S
        · rw [indicator_of_not_mem h,indicator_of_mem hx,hSupp i x (fun hi=>h ⟨hx,hi⟩)]
        · rw [indicator_of_not_mem h,indicator_of_not_mem hx]
    have hset:S∩U i=s∩(U i∩U k):=by unfold S; ext x;simp [and_assoc,and_comm,and_left_comm]
    have hμ:(μ i).restrict (S∩U i)=(μ k).restrict (S∩U i):=by
      rw [hset,←Measure.restrict_restrict hs,hOverlap i k,Measure.restrict_restrict hs]
    rw [←lintegral_indicator hS,←hInd,lintegral_indicator hSi,hμ,←lintegral_indicator hSi,hInd,lintegral_indicator hS]
  simp_rw [hlocal]
  rw [←lintegral_finset_sum _ (fun i _=>hρ i)]
  simp_rw [hSum,lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter]

#print axioms gluedAtlasMeasure_restrict
end
end ChernFive

namespace ChernFive
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 16000
variable {M J:Type*} [MeasurableSpace M] [Fintype J]

theorem gluedAtlasMeasure_integral (μ:J→Measure M) (ρ:J→M→ℝ) (F:M→ℝ)
    (hρ:∀ i,Measurable (ρ i)) (hPos:∀ i x,0≤ρ i x)
    (hI:∀ i,Integrable (fun x=>ρ i x*F x) (μ i)):
    Integrable F (gluedAtlasMeasure μ (fun i x=>ENNReal.ofReal (ρ i x)))∧
    (∫ x,F x ∂gluedAtlasMeasure μ (fun i x=>ENNReal.ofReal (ρ i x)))=atlasIntegral μ ρ F:=by
  let ν:J→Measure M:=fun i=>(μ i).withDensity (fun x=>ENNReal.ofReal (ρ i x))
  have hIi (i:J):Integrable F (ν i):=by
    unfold ν
    rw [integrable_withDensity_iff_integrable_smul₀' ((hρ i).ennreal_ofReal.aemeasurable)
      (Filter.Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
    simpa [ENNReal.toReal_ofReal,hPos i,smul_eq_mul] using hI i
  have hIall:Integrable F (Measure.sum ν):=by
    rw [Measure.sum_fintype]
    exact integrable_finset_sum_measure.2 (fun i _=>hIi i)
  refine ⟨hIall,?_⟩
  change (∫ x,F x ∂Measure.sum ν)=_
  rw [integral_sum_measure hIall,tsum_fintype]
  unfold atlasIntegral
  apply Finset.sum_congr rfl
  intro i hi
  change (∫ x,F x ∂(μ i).withDensity (fun x=>ENNReal.ofReal (ρ i x)))=_
  rw [integral_withDensity_eq_integral_toReal_smul ((hρ i).ennreal_ofReal)
    (Filter.Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal,hPos i,smul_eq_mul]

theorem gluedAtlasMeasure_open_pos {M J:Type*} [TopologicalSpace M] [MeasurableSpace M]
    [Fintype J] [OpensMeasurableSpace M]
    (μ:J→Measure M) (ρ:J→M→ℝ≥0∞) (U:J→Set M)
    (hU:∀ i,MeasurableSet (U i))
    (hOverlap:∀ i k,(μ i).restrict (U i∩U k)=(μ k).restrict (U i∩U k))
    (hρ:∀ i,Measurable (ρ i)) (hSupp:∀ i x,x∉U i→ρ i x=0)
    (hSum:∀ x,∑ i,ρ i x=1) (hCover:∀ x,∃ i,x∈U i)
    (hLocal:∀ i O,IsOpen O→(O∩U i).Nonempty→μ i (O∩U i)≠0):
    (gluedAtlasMeasure μ ρ).IsOpenPosMeasure:=by
  constructor
  intro O hO hne hzero
  obtain ⟨x,hx⟩:=hne
  obtain ⟨i,hi⟩:=hCover x
  have hEq:=gluedAtlasMeasure_restrict μ ρ U hU hOverlap hρ hSupp hSum i
  have he:=congrArg (fun ν:Measure M=>ν O) hEq
  change (gluedAtlasMeasure μ ρ).restrict (U i) O=(μ i).restrict (U i) O at he
  rw [Measure.restrict_apply hO.measurableSet,Measure.restrict_apply hO.measurableSet] at he
  have hp:gluedAtlasMeasure μ ρ (O∩U i)=0:=measure_mono_null inter_subset_left hzero
  exact hLocal i O hO ⟨x,hx,hi⟩ (he ▸ hp)

#print axioms gluedAtlasMeasure_integral
#print axioms gluedAtlasMeasure_open_pos
end
end ChernFive
