import Moments
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
open scoped BigOperators
namespace ChernFive
noncomputable section
def pairDefect (l : Ix→ℝ) (b : ℝ) (p : Ix×Ix) : ℝ := -l p.1*l p.2-b
def defect (l : Ix→ℝ) (b : ℝ) : ℝ := max 0 (Finset.univ.sup' Finset.univ_nonempty (pairDefect l b))
def pairF (l : Ix→ℝ) (b : ℝ) (p : Ix×Ix) : ℝ := (l p.1-l p.2)^2*(b+l p.1*l p.2)^2
def defectF (l : Ix→ℝ) (b : ℝ) : ℝ := ∑ p : Ix×Ix,pairF l b p
theorem defect_nonneg (l : Ix→ℝ) (b : ℝ) : 0≤defect l b := le_max_left _ _
theorem pairDefect_le (l : Ix→ℝ) (b : ℝ) (i j : Ix) : pairDefect l b (i,j)≤defect l b :=
  (Finset.le_sup' (pairDefect l b) (Finset.mem_univ (i,j))).trans (le_max_right _ _)
theorem defect_attained (l : Ix→ℝ) (b : ℝ) (h : 0<defect l b) : ∃ i j,defect l b=pairDefect l b (i,j) := by
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image (Finset.univ : Finset (Ix×Ix)) (pairDefect l b) Finset.univ_nonempty
  have hsup : Finset.univ.sup' Finset.univ_nonempty (pairDefect l b)=pairDefect l b p := le_antisymm
    (Finset.sup'_le _ _ hp) (Finset.le_sup' _ (Finset.mem_univ p))
  unfold defect at h ⊢
  rw [hsup] at h ⊢
  have hp0 : 0≤pairDefect l b p := by by_contra hn; have hh:=max_eq_left (le_of_not_ge hn); rw [hh] at h; exact (lt_irrefl 0 h)
  exact ⟨p.1,p.2,max_eq_right hp0⟩
theorem defectF_cube (l : Ix→ℝ) (b : ℝ) (hb : 0≤b) : 8*(defect l b)^3≤defectF l b := by
  let e:=defect l b
  have he0 : 0≤e:=defect_nonneg l b
  have hf0 : ∀ p,0≤pairF l b p:=fun p=>mul_nonneg (sq_nonneg _) (sq_nonneg _)
  by_cases h:e=0
  · change 8*e^3≤_; rw [h]; simp [defectF,Finset.sum_nonneg fun _ _=>hf0 _]
  have he : 0<e:=lt_of_le_of_ne he0 (Ne.symm h)
  obtain ⟨i,j,hij⟩ := defect_attained l b he
  change e= -l i*l j-b at hij
  have hne : i≠j:=by intro hh; subst j; nlinarith [sq_nonneg (l i)]
  have hpne : (i,j)≠(j,i):=fun q=>hne (congrArg Prod.fst q)
  have hsum : pairF l b (i,j)+pairF l b (j,i)≤defectF l b:=by
    unfold defectF
    have hs : ({(i,j),(j,i)} : Finset (Ix×Ix))⊆Finset.univ:= Finset.subset_univ _
    have hh:=Finset.sum_le_sum_of_subset_of_nonneg hs (fun p _ _=>hf0 p)
    simpa [Finset.sum_insert, hpne] using hh
  have hsq : (l i-l j)^2≥4*e:=by nlinarith [sq_nonneg (l i+l j)]
  have hpair : pairF l b (i,j)=(l i-l j)^2*e^2:=by unfold pairF; change _*(b+l i*l j)^2=_; rw [hij]; ring
  have hswap : pairF l b (j,i)=pairF l b (i,j):=by unfold pairF; ring
  rw [hswap,hpair] at hsum
  have hprod:=mul_le_mul_of_nonneg_right hsq (sq_nonneg e)
  change 8*e^3≤_; nlinarith
#print axioms defectF_cube
end
end ChernFive
