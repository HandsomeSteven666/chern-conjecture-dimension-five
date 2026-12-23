import Mathlib.Data.List.Count
import Mathlib.Tactic.Tauto
namespace ChernFive
structure HighGraphRow where
  traces : List ℕ
  kinds : List ℕ
  edges : List (ℕ×ℕ×ℕ)
  deriving DecidableEq
def graphRowWeight (g : HighGraphRow) : ℕ :=
  g.traces.sum+(g.kinds.map (fun v=>v-1)).sum+(g.edges.map (fun e=>e.2.2)).sum
def graphRowValence (g : HighGraphRow) (i : ℕ) : ℕ :=
  (g.edges.filter (fun e=>e.1=i)).length+(g.edges.filter (fun e=>e.2.1=i)).length
def highGraphCheck (g : HighGraphRow) : Bool :=
  g.traces.all (fun r=>decide (3≤r ∧ r≤5)) &&
  g.kinds.all (fun r=>decide (3≤r ∧ r≤5)) &&
  g.edges.all (fun e=>decide (e.1<g.kinds.length ∧ e.2.1<g.kinds.length ∧
    e.2.2≤4 ∧ (e.1=e.2.1→2≤e.2.2))) &&
  (List.range g.kinds.length).all (fun i=>decide (graphRowValence g i=g.kinds.getD i 0)) &&
  decide (graphRowWeight g≤20) &&
  decide (g.kinds.count 5≤2)
theorem highGraphCheck_sound (g : HighGraphRow) (h : highGraphCheck g=true) :
    (∀ r∈g.traces,3≤r ∧ r≤5) ∧
    (∀ r∈g.kinds,3≤r ∧ r≤5) ∧
    (∀ e∈g.edges,e.1<g.kinds.length ∧ e.2.1<g.kinds.length ∧ e.2.2≤4 ∧
      (e.1=e.2.1→2≤e.2.2)) ∧
    (∀ i<g.kinds.length,graphRowValence g i=g.kinds.getD i 0) ∧
    graphRowWeight g≤20 ∧ g.kinds.count 5≤2 := by
  unfold highGraphCheck at h
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_range] at h
  tauto
#print axioms highGraphCheck_sound
end ChernFive
