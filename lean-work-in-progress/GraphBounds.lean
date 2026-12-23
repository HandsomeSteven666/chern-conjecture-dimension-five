import GraphComponents
import Mathlib.Data.Fintype.BigOperators
open scoped BigOperators
namespace ChernFive
noncomputable section
variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E]
lemma three_entry_sq (T : Three) (i j k : Ix) : (T i j k)^2≤sqT T := by
  unfold sqT
  calc
    _ ≤ ∑ k', (T i j k')^2 := Finset.single_le_sum (fun _ _=>sq_nonneg _) (Finset.mem_univ k)
    _ ≤ ∑ j',∑ k',(T i j' k')^2 := Finset.single_le_sum (fun _ _=>Finset.sum_nonneg fun _ _=>sq_nonneg _) (Finset.mem_univ j)
    _ ≤ _ := Finset.single_le_sum (fun _ _=>Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>sq_nonneg _) (Finset.mem_univ i)
lemma fourth_entry_sq (U : Fourth) (i j k t : Ix) : (U i j k t)^2≤normFourth U := by
  unfold normFourth
  calc
    _ ≤ ∑ t', (U i j k t')^2 := Finset.single_le_sum (fun _ _=>sq_nonneg _) (Finset.mem_univ t)
    _ ≤ ∑ k',∑ t',(U i j k' t')^2 := Finset.single_le_sum (fun _ _=>Finset.sum_nonneg fun _ _=>sq_nonneg _) (Finset.mem_univ k)
    _ ≤ ∑ j',∑ k',∑ t',(U i j' k' t')^2 := Finset.single_le_sum (fun _ _=>Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>sq_nonneg _) (Finset.mem_univ j)
    _ ≤ _ := Finset.single_le_sum (f:=fun i'=>∑ j' : Ix,∑ k' : Ix,∑ t' : Ix,(U i' j' k' t')^2) (fun _ _=>Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>sq_nonneg _) (Finset.mem_univ i)
lemma component3_abs (T : Three) (h : sqT T≤1) (a : List Ix) : |component3 T a|≤1 := by
  rcases a with _|⟨i,a⟩
  · norm_num [component3]
  rcases a with _|⟨j,a⟩
  · norm_num [component3]
  rcases a with _|⟨k,a⟩
  · norm_num [component3]
  cases a with
  | nil =>
    have h' := (three_entry_sq T i j k).trans h
    simp only [component3,abs_le]
    constructor <;> nlinarith
  | cons => norm_num [component3]
lemma component4_abs (U : Fourth) (h : normFourth U≤4) (a : List Ix) : |component4 U a|≤2 := by
  rcases a with _|⟨i,a⟩
  · norm_num [component4]
  rcases a with _|⟨j,a⟩
  · norm_num [component4]
  rcases a with _|⟨k,a⟩
  · norm_num [component4]
  rcases a with _|⟨t,a⟩
  · norm_num [component4]
  cases a with
  | nil =>
    have h' := (fourth_entry_sq U i j k t).trans h
    simp only [component4,abs_le]
    constructor <;> nlinarith
  | cons => norm_num [component4]
lemma actualComponent_abs (T : Three) (U : Fourth) (hT : sqT T≤1) (hU : normFourth U≤4) (r : ℕ) (a : List Ix) :
    |actualComponent T U r a|≤if r=4 then 2 else 1 := by
  by_cases h3:r=3
  · subst r; simpa [actualComponent] using component3_abs T hT a
  · by_cases h4:r=4
    · subst r; simpa [actualComponent] using component4_abs U hU a
    · simp [actualComponent,h3,h4]
theorem low_graph_bound (G : TensorGraph E V) (l : Ix→ℝ) (T : Three) (U : Fourth)
    (h2 : moment l 2=1) (hT : sqT T≤1) (hU : normFourth U≤4)
    (he : Fintype.card E≤6) (hv : (Finset.univ.filter fun v=>G.kind v=4).card≤2) :
    |evalGraph G l (actualComponent T U)|≤100000 := by
  classical
  unfold evalGraph
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _x : E→Ix,(2:ℝ)^((Finset.univ.filter fun v=>G.kind v=4).card) := by
      apply Finset.sum_le_sum;intro x _
      rw [abs_mul,Finset.abs_prod,Finset.abs_prod]
      have hE : (∏ e,|(l (x e))^(G.power e)|)≤1 := by
        simpa using Finset.prod_le_prod (fun e _=>abs_nonneg ((l (x e))^(G.power e)))
          (fun e _=>graph_edge_weight l h2 (G.power e) (x e))
      have hV : (∏ v,|actualComponent T U (G.kind v) ((G.slots v).map x)|)≤∏ v,if G.kind v=4 then (2:ℝ) else 1 :=
        Finset.prod_le_prod (fun v _=>abs_nonneg _) (fun v _=>actualComponent_abs T U hT hU _ _)
      have hh : (∏ v,if G.kind v=4 then (2:ℝ) else 1)=(2:ℝ)^((Finset.univ.filter fun v=>G.kind v=4).card) := by
        rw [←Finset.prod_filter,Finset.prod_const]
      rw [hh] at hV
      exact (mul_le_mul hE hV (Finset.prod_nonneg fun _ _=>abs_nonneg _) (by norm_num)).trans (by simp)
    _ = (5:ℝ)^(Fintype.card E)*(2:ℝ)^((Finset.univ.filter fun v=>G.kind v=4).card) := by simp [Fintype.card_fun, Fintype.card_fin]
    _ ≤ (5:ℝ)^6*(2:ℝ)^2 := by gcongr <;> norm_num <;> assumption
    _ ≤ 100000 := by norm_num
#print axioms low_graph_bound
end
end ChernFive
