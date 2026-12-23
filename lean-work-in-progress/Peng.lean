import NearDefect
import TensorContract
open scoped BigOperators
namespace ChernFive
noncomputable section
set_option maxHeartbeats 100000
/-- The pointwise principal-frame Peng symbol. -/
def pengSymbol (l : Ix→ℝ) (i j k : Ix) : ℝ := 2*((l i)^2+(l j)^2+(l k)^2)-(l i+l j+l k)^2
/-- Bound given the exact maximum of negative pairwise curvature products. -/
theorem pengSymbol_defect_bound (l : Ix→ℝ) (b : ℝ) (hb : 0≤b) (h2 : moment l 2=1)
    (i j k : Ix) : pengSymbol l i j k≤1+4*b+4*defect l b := by
  let e:=defect l b
  have he : 0≤e:=defect_nonneg l b
  have hp (a c : Ix) : -(l a*l c)≤b+e := by
    have h:=pairDefect_le l b a c
    unfold pairDefect at h
    change -l a*l c-b≤e at h
    linarith
  have hsingle (a : Ix) : (l a)^2≤1 := by
    have h := Finset.single_le_sum (f:=fun z=> (l z)^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ a)
    change (l a)^2≤moment l 2 at h
    simpa [h2] using h
  by_cases hij:i=j
  · subst j
    unfold pengSymbol
    have hprod:=hp i k
    have hk:=hsingle k
    change _≤1+4*b+4*e
    nlinarith
  by_cases hik:i=k
  · subst k
    unfold pengSymbol
    have hprod:=hp i j
    have hj:=hsingle j
    change _≤1+4*b+4*e
    nlinarith
  by_cases hjk:j=k
  · subst k
    unfold pengSymbol
    have hprod:=hp i j
    have hi:=hsingle i
    change _≤1+4*b+4*e
    nlinarith
  have h3 : (l i)^2+(l j)^2+(l k)^2≤1 := by
    have hsubset : ({i,j,k}:Finset Ix)⊆Finset.univ:=Finset.subset_univ _
    have h:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun a=>(l a)^2) hsubset (fun z _ _=>sq_nonneg _)
    change _≤moment l 2 at h
    rw [h2] at h
    simpa [Finset.sum_insert,hij,hik,hjk,add_assoc] using h
  have hsign : 0≤l i*l j ∨ 0≤l i*l k ∨ 0≤l j*l k := by
    by_cases h:0≤l i
    · by_cases h':0≤l j
      · exact Or.inl (mul_nonneg h h')
      · by_cases h'':0≤l k
        · exact Or.inr (Or.inl (mul_nonneg h h''))
        · exact Or.inr (Or.inr (mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge h') (le_of_not_ge h'')))
    · by_cases h':0≤l j
      · by_cases h'':0≤l k
        · exact Or.inr (Or.inr (mul_nonneg h' h''))
        · exact Or.inr (Or.inl (mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge h) (le_of_not_ge h'')))
      · exact Or.inl (mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge h) (le_of_not_ge h'))
  have hIJ:=hp i j;have hIK:=hp i k;have hJK:=hp j k
  unfold pengSymbol
  change _≤1+4*b+4*e
  rcases hsign with h|h|h <;> nlinarith
#print axioms pengSymbol_defect_bound
end
end ChernFive
