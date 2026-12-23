import MeasuredAtlas

open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
namespace ChernFive
noncomputable section

-- Adapted with acknowledgement from ChernFive.AtlasIntegralGlue and
-- AtlasCompactGlue, replacing the closed-manifold zero flux by the actual
-- separately glued boundary density and its local flux terms.
variable {M B J:Type*} [MeasurableSpace M] [MeasurableSpace B] [Fintype J]

def atlasIntegral (μ:J→Measure M) (ρ:J→M→ℝ) (f:M→ℝ):ℝ:=
    ∑ i,∫ x,ρ i x*f x ∂μ i

theorem atlasIntegral_local (μ:J→Measure M) (U:J→Set M) (ρ:J→M→ℝ)
    (k:J) (f:M→ℝ)
    (hU:∀ i,MeasurableSet (U i))
    (hOverlap:∀ i,(μ i).restrict (U i∩U k)=(μ k).restrict (U i∩U k))
    (hρ:∀ i x,x∉U i→ρ i x=0)
    (hSum:∀ x,∑ i,ρ i x=1)
    (hf:∀ x,x∉U k→f x=0)
    (hI:∀ i,Integrable (fun x=>ρ i x*f x) (μ k)):
    atlasIntegral μ ρ f=∫ x,f x ∂μ k:=by
  have hlocal (i:J):(∫ x,ρ i x*f x ∂μ i)=(∫ x,ρ i x*f x ∂μ k):=by
    have hSet:MeasurableSet (U i∩U k):=(hU i).inter (hU k)
    have hout:∀ x∉U i∩U k,ρ i x*f x=0:=by
      intro x hx
      by_cases hi:x∈U i
      · exact mul_eq_zero.mpr (Or.inr (hf x (fun hk=>hx ⟨hi,hk⟩)))
      · exact mul_eq_zero.mpr (Or.inl (hρ i x hi))
    have hInd:(U i∩U k).indicator (fun x=>ρ i x*f x)=fun x=>ρ i x*f x:=by
      funext x
      by_cases hx:x∈U i∩U k
      · simp [hx]
      · simp [hx,hout x hx]
    rw [←hInd,integral_indicator hSet,integral_indicator hSet,hOverlap i]
  unfold atlasIntegral
  simp_rw [hlocal]
  rw [←integral_finset_sum _ (fun i _=>hI i)]
  have hpoint:(fun x=>∑ i,ρ i x*f x)=f:=by
    funext x
    rw [←Finset.sum_mul,hSum,one_mul]
  rw [hpoint]

theorem atlasIntegral_sum_local (μ:J→Measure M) (U:J→Set M) (ρ:J→M→ℝ)
    (D:M→ℝ) (d:J→M→ℝ)
    (hU:∀ i,MeasurableSet (U i))
    (hOverlap:∀ i k,(μ i).restrict (U i∩U k)=(μ k).restrict (U i∩U k))
    (hρ:∀ i x,x∉U i→ρ i x=0) (hSum:∀ x,∑ i,ρ i x=1)
    (hD:∀ x,D x=∑ i,d i x)
    (hd:∀ i x,x∉U i→d i x=0)
    (hIleft:∀ i j,Integrable (fun x=>ρ j x*d i x) (μ j))
    (hIright:∀ i j,Integrable (fun x=>ρ j x*d i x) (μ i)):
    atlasIntegral μ ρ D=∑ i,∫ x,d i x ∂μ i:=by
  unfold atlasIntegral
  have h (j:J):(∫ x,ρ j x*D x ∂μ j)=∑ i,∫ x,ρ j x*d i x ∂μ j:=by
    simp_rw [hD,Finset.mul_sum]
    rw [integral_finset_sum _ (fun i _=>hIleft i j)]
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  change atlasIntegral μ ρ (d i)=_
  exact atlasIntegral_local μ U ρ i (d i) hU (fun j=>hOverlap j i) hρ hSum (hd i) (fun j=>hIright i j)

end
end ChernFive
