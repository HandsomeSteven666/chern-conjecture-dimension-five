-- Adapted from the Chern-five shared coordinate-flux proof; dimension independent.
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum
open MeasureTheory Set
open scoped BigOperators
namespace ChernFive
noncomputable section

theorem compact_derivative_integral_zero (f : ℝ→ℝ) (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) : ∫ x,deriv f x=0 := by
  have hi := (hf.continuous_deriv (by norm_num : (1:WithTop ℕ∞)≤1)).integrable_of_hasCompactSupport (μ:=volume) hc.deriv
  have h := integral_add_compl (μ:=volume) (f:=deriv f) (s:=Iic (0:ℝ)) measurableSet_Iic hi
  rw [compl_Iic] at h
  rw [hc.integral_Iic_deriv_eq hf, hc.integral_Ioi_deriv_eq hf, add_neg_cancel] at h
  exact h.symm

/-- A coordinate flux with compact support along each coordinate line
has zero integral of its coordinate derivative, by actual Fubini
and the fundamental theorem of calculus. -/
theorem coordinate_flux_zero {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (f : ℝ×X→ℝ) (g : ℝ×X→ℝ)
    (hg : Integrable g (volume.prod μ))
    (hDiff : ∀ y,ContDiff ℝ 1 (fun x=>f (x,y)))
    (hCompact : ∀ y,HasCompactSupport (fun x=>f (x,y)))
    (hDeriv : ∀ x y,g (x,y)=deriv (fun t=>f (t,y)) x) :
    (∫ p,g p ∂(volume.prod μ))=0 := by
  rw [integral_prod_symm g hg]
  have hh : ∀ y,(∫ x,g (x,y))=0 := by
    intro y
    simp_rw [hDeriv]
    exact compact_derivative_integral_zero _ (hDiff y) (hCompact y)
  simp_rw [hh]
  simp

#print axioms coordinate_flux_zero
end
end ChernFive
