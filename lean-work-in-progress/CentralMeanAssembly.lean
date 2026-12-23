import CentralReal
open scoped BigOperators
namespace ChernFive
noncomputable section
set_option maxHeartbeats 35000
def graphMeanEval {n : ℕ} (a μ : Fin (n+1)→ℝ) : ℝ :=∑ i,a i*μ i
def graphMeanError {n : ℕ} (a : Fin (n+1)→ℝ) (B : Fin n→ℝ) : ℝ := ∑ i,B i*|a i.succ|
theorem graphMean_remainder {n : ℕ} (a μ : Fin (n+1)→ℝ) (B : Fin n→ℝ)
    (h0 : μ 0=1) (hB : ∀ i,|μ i.succ|≤B i) :
    |graphMeanEval a μ-a 0|≤graphMeanError a B := by
  unfold graphMeanEval graphMeanError
  rw [Fin.sum_univ_succ,h0,mul_one,add_sub_cancel_left]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum;intro i _
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hB i) (abs_nonneg _)
theorem central_mean_bound {n m : ℕ} (p : Fin (n+1)→ℝ) (e : Fin (m+1)→Fin (n+1)→ℝ)
    (μ : Fin (n+1)→ℝ) (B : Fin n→ℝ) (J t R : ℝ)
    (hJ : 0≤J) (hR : |t|≤R) (h0 : μ 0=1) (hB : ∀ i,|μ i.succ|≤B i) :
    J*graphMeanEval p μ+(∑ j,t^j.val*graphMeanEval (e j) μ)≤
      J*p 0+(∑ j,t^j.val*e j 0)+J*graphMeanError p B+(∑ j,R^j.val*graphMeanError (e j) B) := by
  have hB0 (i : Fin n) : 0≤B i := (abs_nonneg _).trans (hB i)
  have hE (a : Fin (n+1)→ℝ) : 0≤graphMeanError a B := by unfold graphMeanError;exact Finset.sum_nonneg fun i _=>mul_nonneg (hB0 i) (abs_nonneg _)
  have hp := (le_abs_self (graphMeanEval p μ-p 0)).trans (graphMean_remainder p μ B h0 hB)
  have he (j : Fin (m+1)) : t^j.val*(graphMeanEval (e j) μ-e j 0)≤R^j.val*graphMeanError (e j) B := by
    calc
      _≤|t^j.val*(graphMeanEval (e j) μ-e j 0)| := le_abs_self _
      _=|t|^j.val*|graphMeanEval (e j) μ-e j 0| := by rw [abs_mul,abs_pow]
      _≤_ := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hR _) (graphMean_remainder (e j) μ B h0 hB) (abs_nonneg _) (pow_nonneg ((abs_nonneg _).trans hR) _)
  have hs := Finset.sum_le_sum (fun j (_:j∈Finset.univ)=>he j)
  have hp' := mul_le_mul_of_nonneg_left hp hJ
  simp only [mul_sub,Finset.sum_sub_distrib] at hs hp'
  linarith only [hs,hp']
#print axioms central_mean_bound
end
end ChernFive
