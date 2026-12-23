import Moments
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
open scoped BigOperators
namespace ChernFive
noncomputable section
abbrev Three := Ix→Ix→Ix→ℝ
def sqT (T : Three) : ℝ := ∑ i,∑ j,∑ k,(T i j k)^2
theorem sqT_nonneg (T : Three) : 0≤sqT T := by
  unfold sqT
  exact Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>sq_nonneg _
theorem tensor_contract_cauchy {ι : Type*} [Fintype ι] (f g : ι→ℝ) :
    (∑ i,f i*g i)^2≤(∑ i,(f i)^2)*(∑ i,(g i)^2) :=
  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
#print axioms tensor_contract_cauchy
end
end ChernFive
