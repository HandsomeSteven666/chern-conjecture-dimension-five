import OpenEinsteinTopology
import Mathlib.Algebra.BigOperators.Fin
open scoped BigOperators
namespace ChernFive
noncomputable section
variable {L M V : Type*} [Fintype L] [Fintype M] [Fintype V] [DecidableEq L]
def followTopology (A : EinsteinWord L M V) (a : L) : List M→Option L
  | []=>some a
  | e::es=>if a=A.left e then followTopology A (A.right e) es
      else if a=A.right e then followTopology A (A.left e) es else none
theorem followTopology_sound (A : EinsteinWord L M V) (a b : L) (es : List M)
    (h : followTopology A a es=some b) :
    Relation.EqvGen (edgeConstraint A) a b := by
  induction es generalizing a b with
  | nil=>
    simp [followTopology] at h
    subst b
    exact Relation.EqvGen.refl _
  | cons e es ih=>
    simp only [followTopology] at h
    split at h
    · rename_i he
      exact Relation.EqvGen.trans _ (A.right e) _ (Relation.EqvGen.rel _ _ ⟨e,he.symm,rfl⟩) (ih _ _ h)
    · split at h
      · rename_i he
        exact Relation.EqvGen.trans _ (A.left e) _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e,rfl,he.symm⟩)) (ih _ _ h)
      · contradiction
theorem topologyPathTable_sound (A : EinsteinWord L M V) {C : Type*} (φ : L→C) (rep : C→L)
    (paths : L→List M) (h : ∀ x,followTopology A x (paths x)=some (rep (φ x))) :
    ∀ x,Relation.EqvGen (edgeConstraint A) x (rep (φ x)) := by
  intro x;exact followTopology_sound A x _ (paths x) (h x)
def mappedPowerList {m n : Nat} (φ : Fin m→Fin n) (p : Fin m→Nat) : List Nat :=
  List.ofFn (fun j=>(List.ofFn fun a : Fin m=>if φ a=j then p a else 0).sum)
theorem list_ofFn_sum_nat {m : Nat} (f : Fin m→Nat) : (List.ofFn f).sum=∑ i,f i := by
  induction m with
  | zero=>simp
  | succ m ih=>rw [List.ofFn_succ,List.sum_cons,Fin.sum_univ_succ,ih]
theorem mappedPowerList_get {m n : Nat} (φ : Fin m→Fin n) (p : Fin m→Nat) (j : Fin n) :
    (mappedPowerList φ p).getD j.val 0=∑ a,if φ a=j then p a else 0 := by
  unfold mappedPowerList
  have hj : j.val<(List.ofFn fun j : Fin n=>(List.ofFn fun a : Fin m=>if φ a=j then p a else 0).sum).length := by simpa using j.isLt
  rw [List.getD,List.getElem?_eq_getElem hj,Option.getD_some,List.getElem_ofFn]
  exact list_ofFn_sum_nat _
#print axioms followTopology_sound
#print axioms topologyPathTable_sound
#print axioms mappedPowerList_get
end
end ChernFive
