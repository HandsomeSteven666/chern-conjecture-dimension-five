import TensorContract
import Mathlib.Data.Fintype.Pi
import SymFourth
open scoped BigOperators
namespace ChernFive
noncomputable section
variable {E V E' V' : Type*} [Fintype E] [Fintype V] [Fintype E'] [Fintype V'] [DecidableEq E] [DecidableEq E']
structure TensorGraph (E V : Type*) where
  power : E→ℕ
  kind : V→ℕ
  slots : V→List E
def evalGraph (G : TensorGraph E V) (l : Ix→ℝ) (component : ℕ→List Ix→ℝ) : ℝ :=
  ∑ x : E→Ix, (∏ e,(l (x e))^(G.power e)) *
    (∏ v,component (G.kind v) ((G.slots v).map x))
def assignmentEquiv (e : E'≃E) : (E→Ix)≃(E'→Ix) where
  toFun x := x∘e
  invFun y := y∘e.symm
  left_inv x := by funext i; simp
  right_inv y := by funext i; simp
def relabelGraph (G : TensorGraph E V) (ee : E'≃E) (ev : V'≃V) :
    TensorGraph E' V' where
  power := G.power∘ee
  kind := G.kind∘ev
  slots v := (G.slots (ev v)).map ee.symm
theorem eval_relabel (G : TensorGraph E V) (l : Ix→ℝ) (component : ℕ→List Ix→ℝ)
    (ee : E'≃E) (ev : V'≃V) :
    evalGraph (relabelGraph G ee ev) l component=evalGraph G l component := by
  unfold evalGraph
  rw [←Equiv.sum_comp (assignmentEquiv ee)]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  · exact Equiv.prod_comp ee (fun e => (l (x e))^(G.power e))
  · have hh : ∀ v : V',
      ((relabelGraph G ee ev).slots v).map (assignmentEquiv ee x)=(G.slots (ev v)).map x := by
      intro v
      simp [relabelGraph,assignmentEquiv,List.map_map,Function.comp_def]
    simp_rw [hh]
    exact Equiv.prod_comp ev (fun v=>component (G.kind v) ((G.slots v).map x))
theorem eval_slot_perm (G H : TensorGraph E V) (l : Ix→ℝ) (component : ℕ→List Ix→ℝ)
    (hp : ∀ e,G.power e=H.power e) (hk : ∀ v,G.kind v=H.kind v)
    (hs : ∀ v,(G.slots v).Perm (H.slots v))
    (hc : ∀ r a b,a.Perm b→component r a=component r b) :
    evalGraph G l component=evalGraph H l component := by
  unfold evalGraph
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  · exact Finset.prod_congr rfl (fun e _=>by rw [hp])
  · apply Finset.prod_congr rfl
    intro v _
    rw [hk]
    exact hc _ _ _ ((hs v).map x)
theorem graph_edge_weight (l : Ix→ℝ) (h2 : moment l 2=1) (a : ℕ) (i : Ix) :
    |(l i)^a|≤1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (lambda_abs_le_one l h2 i)
#print axioms eval_relabel
#print axioms eval_slot_perm
end
end ChernFive
