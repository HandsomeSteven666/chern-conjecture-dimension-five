import GraphComponents
import Mathlib.Data.List.Count
import Mathlib.Data.List.FinRange
open scoped BigOperators
namespace ChernFive
noncomputable section
structure RawGraph (m n : ℕ) where
  kind : Fin n→ℕ
  power : Fin m→ℕ
  left : Fin m→Fin n
  right : Fin m→Fin n
def rawSlots {m n : ℕ} (G : RawGraph m n) (v : Fin n) : List (Fin m) :=
  ((List.finRange m).filter (fun e=>G.left e=v))++((List.finRange m).filter (fun e=>G.right e=v))
def rawTensorGraph {m n : ℕ} (G : RawGraph m n) : TensorGraph (Fin m) (Fin n) :=
  ⟨G.power,G.kind,rawSlots G⟩
theorem slot_filter_count {m : ℕ} (p : Fin m→Prop) [DecidablePred p] (e : Fin m) :
    (List.finRange m |>.filter (fun e=>decide (p e))).count e = if p e then 1 else 0 := by
  by_cases h : p e
  · rw [if_pos h,List.count_filter (by simpa using h),List.count_finRange]
  · rw [if_neg h]
    apply List.count_eq_zero.mpr
    intro he
    exact h (by simpa using (List.mem_filter.mp he).2)
theorem rawSlots_count {m n : ℕ} (G : RawGraph m n) (v : Fin n) (e : Fin m) :
    (rawSlots G v).count e = (if G.left e=v then 1 else 0)+(if G.right e=v then 1 else 0) := by
  unfold rawSlots
  rw [List.count_append,slot_filter_count,slot_filter_count]
theorem raw_graph_relabel {m n m' n' : ℕ} (G : RawGraph m n) (H : RawGraph m' n')
    (ee : Fin m'≃Fin m) (ev : Fin n'≃Fin n)
    (hp : ∀ e,H.power e=G.power (ee e))
    (hk : ∀ v,H.kind v=G.kind (ev v))
    (he : ∀ e,(ev (H.left e)=G.left (ee e) ∧ ev (H.right e)=G.right (ee e)) ∨
       (ev (H.left e)=G.right (ee e) ∧ ev (H.right e)=G.left (ee e)))
    (l : Ix→ℝ) (c : ℕ→List Ix→ℝ)
    (hc : ∀ r a b,a.Perm b→c r a=c r b) :
    evalGraph (rawTensorGraph H) l c=evalGraph (rawTensorGraph G) l c := by
  rw [←eval_relabel (rawTensorGraph G) l c ee ev]
  apply eval_slot_perm _ _ _ _ hp hk _ hc
  intro v
  change (rawSlots H v).Perm ((rawSlots G (ev v)).map ee.symm)
  rw [List.perm_iff_count]
  intro e
  rw [rawSlots_count]
  have hm : ((rawSlots G (ev v)).map ee.symm).count e=(rawSlots G (ev v)).count (ee e) := by
    simpa using List.count_map_of_injective (rawSlots G (ev v)) ee.symm ee.symm.injective (ee e)
  rw [hm,rawSlots_count]
  have hL : H.left e=v ↔ ev (H.left e)=ev v := ev.injective.eq_iff.symm
  have hR : H.right e=v ↔ ev (H.right e)=ev v := ev.injective.eq_iff.symm
  simp only [hL,hR]
  rcases he e with h|h
  · simp only [h.1,h.2]
  · simp only [h.1,h.2,add_comm]
#print axioms rawSlots_count
#print axioms raw_graph_relabel
end
end ChernFive
