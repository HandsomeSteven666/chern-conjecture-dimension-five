import GraphSemantics
open scoped BigOperators
namespace ChernFive
noncomputable section
variable {L M V C : Type*} [Fintype L] [Fintype M] [Fintype V] [Fintype C] [DecidableEq L] [DecidableEq C]
structure EinsteinWord (L M V : Type*) where
  left : M→L
  right : M→L
  power : M→ℕ
  kind : V→ℕ
  slots : V→List L
def edgeConstraint (W : EinsteinWord L M V) (a b : L) : Prop :=
  ∃ e, W.left e=a ∧ W.right e=b
def rawEinstein (W : EinsteinWord L M V) (l : Ix→ℝ) (c : ℕ→List Ix→ℝ) : ℝ :=
  ∑ x : L→Ix, (∏ e, if x (W.left e)=x (W.right e) then l (x (W.left e))^(W.power e) else 0) *
    (∏ v,c (W.kind v) ((W.slots v).map x))
def componentPower (W : EinsteinWord L M V) (φ : L→C) (j : C) : ℕ :=
  ∑ e, if φ (W.left e)=j then W.power e else 0
def componentGraph (W : EinsteinWord L M V) (φ : L→C) : TensorGraph C V :=
  ⟨componentPower W φ,W.kind,fun v=>(W.slots v).map φ⟩
def validAssignment (W : EinsteinWord L M V) (x : L→Ix) : Prop :=
  ∀ e,x (W.left e)=x (W.right e)
theorem valid_of_path (W : EinsteinWord L M V) (x : L→Ix) (hx : validAssignment W x) {a b:L}
    (h : Relation.EqvGen (edgeConstraint W) a b) : x a=x b := by
  induction h with
  | rel a b h => obtain ⟨e,h₁,h₂⟩ := h; rw [←h₁,←h₂]; exact hx e
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
noncomputable def validEquiv (W : EinsteinWord L M V) (φ : L→C) (rep : C→L)
    (hrep : ∀ j,φ (rep j)=j) (hedge : ∀ e,φ (W.left e)=φ (W.right e))
    (hpath : ∀ a,Relation.EqvGen (edgeConstraint W) a (rep (φ a))) :
    {x : L→Ix // validAssignment W x} ≃ (C→Ix) where
  toFun x := x.val∘rep
  invFun y := ⟨y∘φ,fun e=>congrArg y (hedge e)⟩
  left_inv x := by
    apply Subtype.ext; funext a
    exact (valid_of_path W x.val x.property (hpath a)).symm
  right_inv y := by funext j; exact congrArg y (hrep j)
theorem groupedPower (W : EinsteinWord L M V) (φ : L→C) (l : Ix→ℝ) (y : C→Ix) :
    (∏ e,l (y (φ (W.left e))) ^ W.power e)=∏ j,l (y j)^componentPower W φ j := by
  classical
  rw [←Finset.prod_fiberwise Finset.univ (φ∘W.left)]
  apply Finset.prod_congr rfl; intro j _
  unfold componentPower
  rw [←Finset.sum_filter]
  have hp (s : Finset M) : (l (y j))^(∑ e ∈ s,W.power e)=∏ e ∈ s,(l (y j))^(W.power e) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha,Finset.prod_insert ha,pow_add,ih]
  rw [hp]
  apply Finset.prod_congr rfl; intro e he
  have h : φ (W.left e)=j := (Finset.mem_filter.mp he).2
  rw [h]
theorem rawEinstein_componentGraph (W : EinsteinWord L M V) (l : Ix→ℝ) (c : ℕ→List Ix→ℝ)
    (φ : L→C) (rep : C→L) (hrep : ∀ j,φ (rep j)=j)
    (hedge : ∀ e,φ (W.left e)=φ (W.right e))
    (hpath : ∀ a,Relation.EqvGen (edgeConstraint W) a (rep (φ a))) :
    rawEinstein W l c=evalGraph (componentGraph W φ) l c := by
  classical
  let f : (L→Ix)→ℝ := fun x=>(∏ e, l (x (W.left e))^(W.power e))*(∏ v,c (W.kind v) ((W.slots v).map x))
  unfold rawEinstein
  calc
    _ = ∑ x : L→Ix, if validAssignment W x then f x else 0 := by
      apply Finset.sum_congr rfl; intro x _
      by_cases hx : validAssignment W x
      · rw [if_pos hx]; unfold f
        simp_rw [if_pos (hx _)]
      · rw [if_neg hx]
        have hbad : ∃ e,x (W.left e)≠x (W.right e) := by simpa [validAssignment] using hx
        obtain ⟨e,he⟩:=hbad
        have hz : (∏ e, if x (W.left e)=x (W.right e) then l (x (W.left e))^(W.power e) else 0)=0 :=
          Finset.prod_eq_zero (Finset.mem_univ e) (if_neg he)
        rw [hz,zero_mul]
    _ = ∑ x : {x : L→Ix // validAssignment W x}, f x.val := by
      rw [←Finset.sum_filter]
      exact (Finset.sum_subtype _ (fun a=>by simp) _)
    _ = _ := by
      rw [←Equiv.sum_comp (validEquiv W φ rep hrep hedge hpath).symm]
      unfold evalGraph
      apply Finset.sum_congr rfl; intro y _
      change (∏ e,l (y (φ (W.left e))) ^ W.power e) * (∏ v,c (W.kind v) ((W.slots v).map (y∘φ))) = _
      rw [groupedPower]
      simp [componentGraph,List.map_map]
#print axioms rawEinstein_componentGraph
end
end ChernFive
