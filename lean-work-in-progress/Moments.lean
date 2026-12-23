import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open scoped BigOperators
namespace ChernFive
noncomputable section
abbrev Ix := Fin 5
def kd (i j : Ix) : ℝ := if i=j then 1 else 0
def shape (l : Ix→ℝ) (i j : Ix) : ℝ := kd i j*l i
def moment (l : Ix→ℝ) (k : ℕ) : ℝ := ∑ i,l i^k
def curvature (l : Ix→ℝ) (b : ℝ) (a i k t : Ix) : ℝ :=
  b*(kd a k*kd i t-kd a t*kd i k)+shape l a k*shape l i t-shape l a t*shape l i k
def comm (l : Ix→ℝ) (b : ℝ) (i j k t : Ix) : ℝ :=
  (l i-l j)*(b+l i*l j)*(kd i k*kd j t-kd i t*kd j k)
theorem lambda_abs_le_one (l : Ix→ℝ) (h2 : moment l 2=1) (i : Ix) : |l i|≤1 := by
  have h : (l i)^2≤moment l 2 := Finset.single_le_sum (fun _ _=>sq_nonneg _) (Finset.mem_univ i)
  rw [h2] at h
  rw [abs_le]
  constructor <;> nlinarith
theorem moment_bound (l : Ix→ℝ) (h2 : moment l 2=1) (k : ℕ) (hk : 2≤k) : |moment l k|≤1 := by
  unfold moment
  calc
    _ ≤ ∑ i,|l i^k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i,(l i)^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_pow,←sq_abs]
      exact pow_le_pow_of_le_one (abs_nonneg _) (lambda_abs_le_one l h2 i) hk
    _ = 1 := h2
#print axioms lambda_abs_le_one
#print axioms moment_bound
end
end ChernFive
