import GraphBounds
open scoped BigOperators
namespace ChernFive
noncomputable section
variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E]
def traceProduct (l : Ix→ℝ) (p : List ℕ) : ℝ := (p.map (moment l)).prod
theorem traceProduct_bound (l : Ix→ℝ) (h2 : moment l 2=1) (p : List ℕ)
    (hp : ∀ r∈p,2≤r) : |traceProduct l p|≤1 := by
  induction p with
  | nil => simp [traceProduct]
  | cons r p ih =>
    unfold traceProduct at *
    simp only [List.map_cons,List.prod_cons,abs_mul]
    have hR := moment_bound l h2 r (hp r (by simp))
    have hP := ih (fun k hk=>hp k (by simp [hk]))
    exact (mul_le_mul hR hP (abs_nonneg _) (by norm_num)).trans (by norm_num)
def graphMonomial (G : TensorGraph E V) (l : Ix→ℝ) (T : Three) (U : Fourth)
    (p : List ℕ) : ℝ :=
  traceProduct l p*evalGraph G l (actualComponent T U)
theorem low_monomial_bound (G : TensorGraph E V) (l : Ix→ℝ) (T : Three) (U : Fourth)
    (p : List ℕ) (hp : ∀ r∈p,2≤r)
    (h2 : moment l 2=1) (hT : sqT T≤1) (hU : normFourth U≤4)
    (he : Fintype.card E≤6) (hv : (Finset.univ.filter fun v=>G.kind v=4).card≤2) :
    |graphMonomial G l T U p|≤100000 := by
  unfold graphMonomial
  rw [abs_mul]
  exact (mul_le_mul (traceProduct_bound l h2 p hp) (low_graph_bound G l T U h2 hT hU he hv)
    (abs_nonneg _) (by norm_num)).trans (by norm_num)
theorem low_residual_bound {I : Type*} [Fintype I]
    (a z : I→ℝ) (r : I→ℕ) (b H : ℝ)
    (hb0 : 0≤b) (hb1 : b≤H) (hz : ∀ i,|z i|≤100000) :
    |∑ i,a i*b^(r i)*z i|≤100000*(∑ i,|a i| *H^(r i)) := by
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hb0 _)]
  have hpow : b^(r i)≤H^(r i) := pow_le_pow_left₀ hb0 hb1 _
  have hA := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
  have hh := mul_le_mul hA (hz i) (abs_nonneg _) (mul_nonneg (abs_nonneg _) (pow_nonneg (hb0.trans hb1) _))
  exact hh.trans (by ring_nf; rfl)
#print axioms low_monomial_bound
#print axioms low_residual_bound
end
end ChernFive
