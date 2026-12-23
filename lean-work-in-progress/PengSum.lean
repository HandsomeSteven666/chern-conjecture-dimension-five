import Peng
open scoped BigOperators
namespace ChernFive
noncomputable section
set_option maxHeartbeats 100000
def P (l : Ix→ℝ) (T : Three) : ℝ := ∑ i,∑ j,∑ k,(l i)^2*(T i j k)^2
def Q (l : Ix→ℝ) (T : Three) : ℝ := ∑ i,∑ j,∑ k,l i*l j*(T i j k)^2
def sumWeighted (T : Three) (w : Ix→Ix→Ix→ℝ) : ℝ := ∑ i,∑ j,∑ k,w i j k*(T i j k)^2
theorem sumWeighted_swap12 (T : Three) (h12:∀ i j k,T i j k=T j i k) (w : Ix→Ix→Ix→ℝ) :
    sumWeighted T (fun i j k=>w j i k)=sumWeighted T w := by
  unfold sumWeighted
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro k _
  rw [h12 j i k]
theorem sumWeighted_swap23 (T : Three) (h23:∀ i j k,T i j k=T i k j) (w : Ix→Ix→Ix→ℝ) :
    sumWeighted T (fun i j k=>w i k j)=sumWeighted T w := by
  unfold sumWeighted
  apply Finset.sum_congr rfl;intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro k _
  rw [h23 i k j]
theorem sumWeighted_add (T : Three) (f g : Ix→Ix→Ix→ℝ) :
    sumWeighted T (fun i j k=>f i j k+g i j k)=sumWeighted T f+sumWeighted T g := by
  unfold sumWeighted
  simp_rw [add_mul,Finset.sum_add_distrib]
theorem sumWeighted_sub (T : Three) (f g : Ix→Ix→Ix→ℝ) :
    sumWeighted T (fun i j k=>f i j k-g i j k)=sumWeighted T f-sumWeighted T g := by
  unfold sumWeighted
  simp_rw [sub_mul,Finset.sum_sub_distrib]
theorem sumWeighted_mul (T : Three) (a : ℝ) (w : Ix→Ix→Ix→ℝ) :
    sumWeighted T (fun i j k=>a*w i j k)=a*sumWeighted T w := by
  unfold sumWeighted
  simp_rw [mul_assoc,Finset.mul_sum]
theorem peng_sum_identity (l : Ix→ℝ) (T : Three) (h12:∀ i j k,T i j k=T j i k)
    (h23:∀ i j k,T i j k=T i k j) : sumWeighted T (pengSymbol l)=3*(P l T-2*Q l T) := by
  have h : pengSymbol l = fun i j k=>(l i)^2+(l j)^2+(l k)^2-2*(l i*l j+l i*l k+l j*l k) := by
    funext i j k; unfold pengSymbol; ring
  rw [h,sumWeighted_sub,sumWeighted_mul,sumWeighted_add,sumWeighted_add,sumWeighted_add,sumWeighted_add]
  have hPj : sumWeighted T (fun _ j _=>(l j)^2)=P l T := sumWeighted_swap12 T h12 (fun i _ _=>(l i)^2)
  have hPk : sumWeighted T (fun _ _ k=>(l k)^2)=P l T := (sumWeighted_swap23 T h23 (fun _ j _=>(l j)^2)).trans hPj
  have hQik : sumWeighted T (fun i _ k=>l i*l k)=Q l T := sumWeighted_swap23 T h23 (fun i j _=>l i*l j)
  have hQjk : sumWeighted T (fun _ j k=>l j*l k)=Q l T := (sumWeighted_swap12 T h12 (fun i _ k=>l i*l k)).trans hQik
  rw [hPj,hPk,hQik,hQjk]
  change P l T+P l T+P l T-2*(Q l T+Q l T+Q l T)=_
  ring
theorem peng_sum_defect_bound (l : Ix→ℝ) (T : Three) (b : ℝ) (hb:0≤b) (h2:moment l 2=1)
    (h12:∀ i j k,T i j k=T j i k) (h23:∀ i j k,T i j k=T i k j) :
    3*(P l T-2*Q l T)≤(1+4*b+4*defect l b)*sqT T := by
  rw [←peng_sum_identity l T h12 h23]
  unfold sumWeighted sqT
  simp_rw [Finset.mul_sum]
  apply Finset.sum_le_sum;intro i _
  apply Finset.sum_le_sum;intro j _
  apply Finset.sum_le_sum;intro k _
  exact mul_le_mul_of_nonneg_right (pengSymbol_defect_bound l b hb h2 i j k) (sq_nonneg _)
#print axioms peng_sum_identity
#print axioms peng_sum_defect_bound
end
end ChernFive
