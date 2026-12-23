import GraphEncoding
import HighGraphSign
import TopologyPathWitness
import Mathlib.Data.Fintype.BigOperators
open scoped BigOperators
namespace ChernFive
noncomputable section
def highRowCode (g : HighGraphRow) : GraphCode where
  nv := g.kinds.length
  ne := g.edges.length
  kinds := g.kinds
  powers := g.edges.map fun q=>q.2.2
  lhs := g.edges.map Prod.fst
  rhs := g.edges.map fun q=>q.2.1
theorem highRowCode_valid (g : HighGraphRow) (h : highGraphCheck g=true) : graphValid (highRowCode g)=true := by
  have he := (highGraphCheck_sound g h).2.2.1
  unfold graphValid highRowCode
  simp only [List.length_map,decide_eq_true_eq,true_and,Bool.true_and,Bool.and_eq_true,List.all_eq_true]
  constructor
  · intro i hi
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi
    exact (he q hq).1
  · intro i hi
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi
    exact (he q hq).2.1
def highRowRaw (g : HighGraphRow) (h : highGraphCheck g=true) : RawGraph g.edges.length g.kinds.length :=
  rawOfCode (highRowCode g) (highRowCode_valid g h)
theorem highRowRaw_kind (g : HighGraphRow) (h : highGraphCheck g=true) (v : Fin g.kinds.length) :
    3≤(highRowRaw g h).kind v ∧ (highRowRaw g h).kind v≤5 := by
  change 3≤g.kinds.getD v.val 0 ∧ g.kinds.getD v.val 0≤5
  have hk : g.kinds.getD v.val 0∈g.kinds := by simpa [List.getD,v.isLt] using (List.getElem_mem (l:=g.kinds) v.isLt)
  exact (highGraphCheck_sound g h).2.1 _ hk
theorem filter_finRange_get_length {α : Type*} (xs : List α) (p : α→Bool) :
    ((List.finRange xs.length).filter (fun i=>p (xs.get i))).length=(xs.filter p).length := by
  have h := List.ofFn_get xs
  rw [List.ofFn_eq_map] at h
  calc
    _ = ((((List.finRange xs.length).map xs.get).filter p)).length := by
      rw [List.filter_map,List.length_map];rfl
    _ = _ := by rw [h]
theorem highRowRaw_valence (g : HighGraphRow) (h : highGraphCheck g=true) (v : Fin g.kinds.length) :
    (rawSlots (highRowRaw g h) v).length=(highRowRaw g h).kind v := by
  have hl (e : Fin g.edges.length) : ((highRowRaw g h).left e=v) ↔ (g.edges.get e).1=v.val := by
    rw [←Fin.val_inj]
    simp [highRowRaw,rawOfCode,highRowCode,List.getD,e.isLt]
  have hr (e : Fin g.edges.length) : ((highRowRaw g h).right e=v) ↔ (g.edges.get e).2.1=v.val := by
    rw [←Fin.val_inj]
    simp [highRowRaw,rawOfCode,highRowCode,List.getD,e.isLt]
  unfold rawSlots
  rw [List.length_append]
  have hL : (fun e : Fin g.edges.length=>decide ((highRowRaw g h).left e=v))=
     (fun e=>decide ((g.edges.get e).1=v.val)) := by funext e;simp only [hl e]
  have hR : (fun e : Fin g.edges.length=>decide ((highRowRaw g h).right e=v))=
     (fun e=>decide ((g.edges.get e).2.1=v.val)) := by funext e;simp only [hr e]
  rw [hL,hR,filter_finRange_get_length g.edges (fun e=>decide (e.1=v.val)),
    filter_finRange_get_length g.edges (fun e=>decide (e.2.1=v.val))]
  exact (highGraphCheck_sound g h).2.2.2.1 v.val v.isLt
def highRowOrder (g : HighGraphRow) (h : highGraphCheck g=true) (v : Fin g.kinds.length) : ℕ :=
  (highRowRaw g h).kind v-2
theorem highRowOrder_kind (g : HighGraphRow) (h : highGraphCheck g=true) (v : Fin g.kinds.length) :
    (highRowRaw g h).kind v=2+highRowOrder g h v := by
  have hh := highRowRaw_kind g h v
  unfold highRowOrder
  omega
theorem highRowOrder_arity (g : HighGraphRow) (h : highGraphCheck g=true) (v : Fin g.kinds.length) :
    2+highRowOrder g h v=(rawSlots (highRowRaw g h) v).length :=
  (highRowOrder_kind g h v).symm.trans (highRowRaw_valence g h v).symm
theorem highRowOrder_range (g : HighGraphRow) (h : highGraphCheck g=true) (v : Fin g.kinds.length) :
    highRowOrder g h v=1∨highRowOrder g h v=2∨highRowOrder g h v=3 := by
  have hh := highRowRaw_kind g h v
  unfold highRowOrder
  omega
theorem highRowRaw_power_sum (g : HighGraphRow) (h : highGraphCheck g=true) :
    (∑ e,(highRowRaw g h).power e)=(g.edges.map (fun e=>e.2.2)).sum := by
  rw [←list_ofFn_sum_nat]
  have he : (highRowRaw g h).power=(fun e=>(g.edges.get e).2.2) := by
    funext e
    simp [highRowRaw,rawOfCode,highRowCode,List.getD,e.isLt]
  rw [he,List.ofFn_eq_map]
  have hh := List.ofFn_get g.edges
  rw [List.ofFn_eq_map] at hh
  simpa only [List.map_map,Function.comp_def] using congrArg (fun xs : List (ℕ×ℕ×ℕ)=> (xs.map (fun e=>e.2.2)).sum) hh
theorem highRowRaw_sign (g : HighGraphRow) (h : highGraphCheck g=true) (hp : highRowSignEven g=true) :
    Even (g.traces.sum+(∑ e,(highRowRaw g h).power e)+g.kinds.length) := by
  rw [highRowRaw_power_sum]
  unfold highRowSignEven at hp
  simp only [decide_eq_true_eq] at hp
  refine ⟨(g.traces.sum+(g.edges.map (fun e=>e.2.2)).sum+g.kinds.length)/2,?_⟩
  omega
#print axioms highRowRaw_valence
#print axioms highRowRaw_sign
end
end ChernFive
