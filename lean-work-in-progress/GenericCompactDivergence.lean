import GenericPiFluxIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod

open Set Filter MeasureTheory
open scoped Topology BigOperators ContDiff
namespace ChernFive
noncomputable section
set_option maxHeartbeats 10000

def genericPd {n:ℕ} (i:Fin (n+1)) (F:(Fin (n+1)→ℝ)→ℝ) (x:Fin (n+1)→ℝ):ℝ:=
  fderiv ℝ F x (Pi.single i 1)

def genericLine {n:ℕ} (i:Fin (n+1)) (t:ℝ) (z:Fin n→ℝ):Fin (n+1)→ℝ:=
  Fin.insertNth (α:=fun _=>ℝ) i t z

theorem genericLine_derivative {n:ℕ} (i:Fin (n+1)) (z:Fin n→ℝ) (t:ℝ):
    HasDerivAt (fun s=>genericLine i s z) (Pi.single i 1) t:=by
  unfold genericLine
  apply hasDerivAt_pi.2
  rw [i.forall_iff_succAbove]
  constructor
  · simpa [Fin.insertNth_apply_same] using hasDerivAt_id t
  · intro j
    simpa [Fin.insertNth_apply_succAbove,Fin.succAbove_ne] using hasDerivAt_const t (z j)

theorem genericLine_contDiff {n:ℕ} (i:Fin (n+1)) (z:Fin n→ℝ):ContDiff ℝ 1 (fun t=>genericLine i t z):=by
  apply contDiff_pi.2
  intro k
  rcases i.eq_self_or_eq_succAbove k with he|⟨j,hj⟩
  · subst k
    simpa [genericLine,Fin.insertNth_apply_same] using (contDiff_id (𝕜:=ℝ) (n:=1))
  · subst k
    simpa [genericLine,Fin.insertNth_apply_succAbove] using (contDiff_const (𝕜:=ℝ) (n:=1) (c:=z j))

theorem genericLine_compact_support {n:ℕ} (i:Fin (n+1)) (z:Fin n→ℝ)
    {F:(Fin (n+1)→ℝ)→ℝ} (hF:HasCompactSupport F):
    HasCompactSupport (fun t=>F (genericLine i t z)):=by
  apply HasCompactSupport.of_support_subset_isCompact (hF.image (continuous_apply i))
  intro t ht
  refine ⟨genericLine i t z,subset_tsupport F ht,?_⟩
  simp [genericLine,Fin.insertNth_apply_same]

theorem compact_genericPd_integral_zero {n:ℕ} (i:Fin (n+1)) {F:(Fin (n+1)→ℝ)→ℝ}
    (hF:ContDiff ℝ 1 F) (hc:HasCompactSupport F):
    (∫ x,genericPd i F x)=0:=by
  have hcont:Continuous (genericPd i F):=
    (hF.continuous_fderiv le_rfl).clm_apply continuous_const
  have hI:=hcont.integrable_of_hasCompactSupport (μ:=volume) (hc.fderiv_apply ℝ (Pi.single i (1:ℝ)))
  apply pi_coordinate_flux_zero i F (genericPd i F) hI
  · intro z
    change ContDiff ℝ 1 (fun t=>F (genericLine i t z))
    exact hF.comp (genericLine_contDiff i z)
  · intro z
    change HasCompactSupport (fun t=>F (genericLine i t z))
    exact genericLine_compact_support i z hc
  · intro t z
    change genericPd i F (genericLine i t z)=deriv (fun s=>F (genericLine i s z)) t
    have hd:HasDerivAt (fun s=>F (genericLine i s z)) (genericPd i F (genericLine i t z)) t:=
      (hF.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt t (genericLine_derivative i z t)
    exact hd.deriv.symm

#print axioms compact_genericPd_integral_zero
end
end ChernFive
