import PengSum
open scoped BigOperators
namespace ChernFive
noncomputable section
set_option maxHeartbeats 200000
def L0 (b : ℝ) (l : Ix→ℝ) : ℝ := moment l 4-(moment l 3)^2-b
lemma pair_square_sum (l : Ix→ℝ) (h2 : moment l 2=1) (i j : Ix) (hij:i≠j) :
    (l i)^2+(l j)^2≤1 := by
  have hsubset : ({i,j}:Finset Ix)⊆Finset.univ:=Finset.subset_univ _
  have h:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun a=>(l a)^2) hsubset (fun z _ _=>sq_nonneg _)
  change _≤moment l 2 at h
  rw [h2] at h
  simpa [Finset.sum_insert,hij] using h
lemma triple_square_sum (l : Ix→ℝ) (h2 : moment l 2=1) (i j k : Ix) (hij:i≠j) (hik:i≠k) (hjk:j≠k) :
    (l i)^2+(l j)^2+(l k)^2≤1 := by
  have hsubset : ({i,j,k}:Finset Ix)⊆Finset.univ:=Finset.subset_univ _
  have h:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun a=>(l a)^2) hsubset (fun z _ _=>sq_nonneg _)
  change _≤moment l 2 at h
  rw [h2] at h
  simpa [Finset.sum_insert,hij,hik,hjk,add_assoc] using h
lemma pengSymbol_le_three (l : Ix→ℝ) (h2 : moment l 2=1) (i j k : Ix) : pengSymbol l i j k≤3 := by
  by_cases hij:i=j
  · subst j
    by_cases hik:i=k
    · subst k; unfold pengSymbol; nlinarith [sq_nonneg (l i)]
    · have h:=pair_square_sum l h2 i k hik
      unfold pengSymbol
      nlinarith [sq_nonneg (l i+l k),sq_nonneg (l i)]
  by_cases hik:i=k
  · subst k
    have h:=pair_square_sum l h2 i j hij
    unfold pengSymbol
    nlinarith [sq_nonneg (l i+l j),sq_nonneg (l i)]
  by_cases hjk:j=k
  · subst k
    have h:=pair_square_sum l h2 i j hij
    unfold pengSymbol
    nlinarith [sq_nonneg (l i+l j),sq_nonneg (l j)]
  have h:=triple_square_sum l h2 i j k hij hik hjk
  unfold pengSymbol
  nlinarith [sq_nonneg (l i+l j+l k)]
theorem peng_sum_le_three (l : Ix→ℝ) (T : Three) (h2:moment l 2=1)
    (h12:∀ i j k,T i j k=T j i k) (h23:∀ i j k,T i j k=T i k j) : P l T-2*Q l T≤sqT T := by
  have h : sumWeighted T (pengSymbol l) ≤3*sqT T := by
    unfold sumWeighted sqT
    simp_rw [Finset.mul_sum]
    apply Finset.sum_le_sum;intro i _
    apply Finset.sum_le_sum;intro j _
    apply Finset.sum_le_sum;intro k _
    exact mul_le_mul_of_nonneg_right (pengSymbol_le_three l h2 i j k) (sq_nonneg _)
  rw [peng_sum_identity l T h12 h23] at h
  linarith
/-- Separability of power products in the two independent principal indices. -/
lemma power_pair_sum (l : Ix→ℝ) (a b : ℕ) :
    (∑ i,∑ j,l i^a*l j^b)=moment l a*moment l b := by unfold moment; simp_rw [Finset.mul_sum,Finset.sum_mul]; exact Finset.sum_comm
def pairSum (f : Ix→Ix→ℝ) : ℝ := ∑ i,∑ j,f i j
lemma pairSum_add (f g : Ix→Ix→ℝ) : pairSum (fun i j=>f i j+g i j)=pairSum f+pairSum g := by unfold pairSum; simp_rw [Finset.sum_add_distrib]
lemma pairSum_sub (f g : Ix→Ix→ℝ) : pairSum (fun i j=>f i j-g i j)=pairSum f-pairSum g := by unfold pairSum; simp_rw [Finset.sum_sub_distrib]
lemma pairSum_mul (a : ℝ) (f : Ix→Ix→ℝ) : pairSum (fun i j=>a*f i j)=a*pairSum f := by unfold pairSum; simp_rw [Finset.mul_sum]
lemma pairSum_pow (l : Ix→ℝ) (a b : ℕ) : pairSum (fun i j=>l i^a*l j^b)=moment l a*moment l b := power_pair_sum l a b
lemma defectF_expand (l : Ix→ℝ) (b : ℝ) (h1 : moment l 1=0) (h2 : moment l 2=1) :
    defectF l b=2*(L0 b l-b*(1-5*b)) := by
  unfold defectF
  rw [Fintype.sum_prod_type]
  have h (i j : Ix) : pairF l b (i,j) =
      b^2*(l i^2*l j^0-2*(l i^1*l j^1)+l i^0*l j^2) +
      2*b*(l i^3*l j^1-2*(l i^2*l j^2)+l i^1*l j^3) +
      (l i^4*l j^2-2*(l i^3*l j^3)+l i^2*l j^4) := by unfold pairF; ring
  change pairSum (fun i j=>pairF l b (i,j))=_
  have hf : (fun i j=>pairF l b (i,j))=(fun i j=>
      b^2*(l i^2*l j^0-2*(l i^1*l j^1)+l i^0*l j^2) +
      2*b*(l i^3*l j^1-2*(l i^2*l j^2)+l i^1*l j^3) +
      (l i^4*l j^2-2*(l i^3*l j^3)+l i^2*l j^4)) := funext fun i=>funext (h i)
  rw [hf]
  simp_rw [pairSum_add,pairSum_sub,pairSum_mul,pairSum_add,pairSum_sub,pairSum_mul,pairSum_pow]
  have h0 : moment l 0=5 := by simp [moment]
  rw [h0,h1,h2]
  unfold L0
  ring
#print axioms peng_sum_le_three
#print axioms defectF_expand
end
end ChernFive
