-- Adapted from the Chern-five shared Fin(n+1) coordinate integration proof.
import GenericCoordinateFlux
import Mathlib.MeasureTheory.Integral.Pi
open scoped BigOperators
open MeasureTheory
namespace ChernFive
noncomputable section

theorem pi_coordinate_flux_zero {n : ℕ} (i : Fin (n+1))
    (f g : (Fin (n+1)→ℝ)→ℝ)
    (hg : Integrable g)
    (hDiff : ∀ y : Fin n→ℝ,ContDiff ℝ 1 (fun t=>f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) i).symm (t,y))))
    (hCompact : ∀ y : Fin n→ℝ,HasCompactSupport (fun t=>f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) i).symm (t,y))))
    (hDeriv : ∀ t y,g ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) i).symm (t,y))=
      deriv (fun s=>f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) i).symm (s,y))) t) :
    ∫ x,g x=0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) i
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) i).symm
  have h' : Integrable (g∘e.symm) (volume.prod (volume : Measure (Fin n→ℝ))) := by
    change Integrable (g∘e.symm)
    exact (he.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hg
  have h := coordinate_flux_zero (volume : Measure (Fin n→ℝ))
    (fun q=>f (e.symm q)) (fun q=>g (e.symm q)) h' hDiff hCompact hDeriv
  change (∫ q,(g∘e.symm) q ∂(volume.prod (volume : Measure (Fin n→ℝ))))=0 at h
  change (∫ q,(g∘e.symm) q)=0 at h
  have hi := he.integral_comp' g
  exact hi.symm.trans h

theorem pi_flux_sum_zero {n : ℕ} (f g : Fin (n+1)→(Fin (n+1)→ℝ)→ℝ)
    (hg : ∀ i,Integrable (g i))
    (hDiff : ∀ i (y : Fin n→ℝ),ContDiff ℝ 1
      (fun t=>f i ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) i).symm (t,y))))
    (hCompact : ∀ i (y : Fin n→ℝ),HasCompactSupport
      (fun t=>f i ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) i).symm (t,y))))
    (hDeriv : ∀ i t y,g i ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) i).symm (t,y))=
      deriv (fun s=>f i ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) i).symm (s,y))) t) :
    ∫ x,∑ i,g i x=0 := by
  rw [integral_finset_sum _ (fun i _=>hg i)]
  exact Finset.sum_eq_zero fun i _=>pi_coordinate_flux_zero i (f i) (g i) (hg i) (hDiff i) (hCompact i) (hDeriv i)
#print axioms pi_coordinate_flux_zero
#print axioms pi_flux_sum_zero
end
end ChernFive
