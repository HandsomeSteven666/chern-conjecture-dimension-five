import CollapsePower
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import GraphSemantics
open scoped BigOperators
namespace ChernFive
noncomputable section
set_option maxHeartbeats 50000
set_option maxRecDepth 3000
variable {L R K ML MR V W C : Type*}
  [Fintype L] [Fintype R] [Fintype K] [Fintype ML] [Fintype MR] [Fintype V] [Fintype W] [Fintype C]
  [DecidableEq L] [DecidableEq R] [DecidableEq K] [DecidableEq C]
structure OpenEinsteinWord (L K M V : Type*) where
  left : M→L⊕K
  right : M→L⊕K
  power : M→ℕ
  kind : V→ℕ
  slots : V→List (L⊕K)
def openEinsteinEval (A : OpenEinsteinWord L K ML V) (l : Ix→ℝ) (c : ℕ→List Ix→ℝ) (z : K→Ix) : ℝ :=
  ∑ x : L→Ix,(∏ e,if Sum.elim x z (A.left e)=Sum.elim x z (A.right e) then l (Sum.elim x z (A.left e))^(A.power e) else 0)*
    (∏ v,c (A.kind v) ((A.slots v).map (Sum.elim x z)))
def joinOpenLeft : L⊕K→(L⊕R)⊕K := Sum.elim (Sum.inl∘Sum.inl) Sum.inr
def joinOpenRight : R⊕K→(L⊕R)⊕K := Sum.elim (Sum.inl∘Sum.inr) Sum.inr
def joinOpenWords (A : OpenEinsteinWord L K ML V) (B : OpenEinsteinWord R K MR W) :
    EinsteinWord ((L⊕R)⊕K) (ML⊕MR) (V⊕W) where
  left := Sum.elim (joinOpenLeft∘A.left) (joinOpenRight∘B.left)
  right := Sum.elim (joinOpenLeft∘A.right) (joinOpenRight∘B.right)
  power := Sum.elim A.power B.power
  kind := Sum.elim A.kind B.kind
  slots := Sum.elim (fun v=>(A.slots v).map joinOpenLeft) (fun w=>(B.slots w).map joinOpenRight)
theorem joinOpenWords_eval (A : OpenEinsteinWord L K ML V) (B : OpenEinsteinWord R K MR W)
    (l : Ix→ℝ) (c : ℕ→List Ix→ℝ) :
    rawEinstein (joinOpenWords A B) l c=∑ z,openEinsteinEval A l c z*openEinsteinEval B l c z := by
  unfold rawEinstein openEinsteinEval
  let e1 := Equiv.sumArrowEquivProdArrow (L⊕R) K Ix
  let e2 := Equiv.sumArrowEquivProdArrow L R Ix
  rw [←Equiv.sum_comp e1.symm,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl;intro z _
  rw [←Equiv.sum_comp e2.symm,Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro x _
  apply Finset.sum_congr rfl;intro y _
  change ((∏ a,if Sum.elim (Sum.elim x y) z ((joinOpenWords A B).left a)=Sum.elim (Sum.elim x y) z ((joinOpenWords A B).right a)
      then l (Sum.elim (Sum.elim x y) z ((joinOpenWords A B).left a))^((joinOpenWords A B).power a) else 0)*
      (∏ v,c ((joinOpenWords A B).kind v) (((joinOpenWords A B).slots v).map (Sum.elim (Sum.elim x y) z))))=_
  unfold joinOpenWords
  simp only [Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,List.map_map]
  have hl : (Sum.elim (Sum.elim x y) z)∘(joinOpenLeft : L⊕K→(L⊕R)⊕K)=Sum.elim x z := by funext s;cases s <;> rfl
  have hr : (Sum.elim (Sum.elim x y) z)∘(joinOpenRight : R⊕K→(L⊕R)⊕K)=Sum.elim y z := by funext s;cases s <;> rfl
  have hl' (s : L⊕K) : Sum.elim (Sum.elim x y) z (joinOpenLeft s)=Sum.elim x z s := congrFun hl s
  have hr' (s : R⊕K) : Sum.elim (Sum.elim x y) z (joinOpenRight s)=Sum.elim y z s := congrFun hr s
  simp_rw [hl,hr,hl',hr']
  ring
def wordWithPower {L' M' V' : Type*} (A : EinsteinWord L' M' V') (p : M'→ℕ) : EinsteinWord L' M' V' :=
  ⟨A.left,A.right,p,A.kind,A.slots⟩
def openWordWithPower {L' K' M' V' : Type*} (A : OpenEinsteinWord L' K' M' V') (p : M'→ℕ) : OpenEinsteinWord L' K' M' V' :=
  ⟨A.left,A.right,p,A.kind,A.slots⟩
theorem topologyWord_collapse {L' M' V' : Type*} [Fintype L'] [Fintype M'] [Fintype V'] [DecidableEq L']
    (A : EinsteinWord L' M' V') (p : M'→ℕ) (φ : L'→C) (rep : C→L')
    (hrep : ∀ j,φ (rep j)=j) (hedge : ∀ a,φ (A.left a)=φ (A.right a))
    (hpath : ∀ a,Relation.EqvGen (edgeConstraint A) a (rep (φ a))) (l : Ix→ℝ) (c : ℕ→List Ix→ℝ) :
    rawEinstein (wordWithPower A p) l c=evalGraph (componentGraph (wordWithPower A p) φ) l c :=
  rawEinstein_componentGraph (wordWithPower A p) l c φ rep hrep hedge hpath
def leftComponentPower (A : OpenEinsteinWord L K ML V) (φ : ((L⊕R)⊕K)→C) (p : ML→ℕ) (j : C) : ℕ :=
  ∑ a,if φ (joinOpenLeft (A.left a))=j then p a else 0
def rightComponentPower (B : OpenEinsteinWord R K MR W) (φ : ((L⊕R)⊕K)→C) (q : MR→ℕ) (j : C) : ℕ :=
  ∑ a,if φ (joinOpenRight (B.left a))=j then q a else 0
theorem joined_component_power (A : OpenEinsteinWord L K ML V) (B : OpenEinsteinWord R K MR W)
    (p : ML→ℕ) (q : MR→ℕ) (φ : ((L⊕R)⊕K)→C) (j : C) :
    componentPower (joinOpenWords (openWordWithPower A p) (openWordWithPower B q)) φ j=
      leftComponentPower A φ p j+rightComponentPower B φ q j := by
  unfold componentPower leftComponentPower rightComponentPower joinOpenWords openWordWithPower
  rw [Fintype.sum_sum_type]
  rfl
theorem topologyPair_factorization (A : OpenEinsteinWord L K ML V) (B : OpenEinsteinWord R K MR W)
    (p : ML→ℕ) (q : MR→ℕ) (φ : ((L⊕R)⊕K)→C) (rep : C→((L⊕R)⊕K))
    (hrep : ∀ j,φ (rep j)=j)
    (hedge : ∀ a,φ ((joinOpenWords A B).left a)=φ ((joinOpenWords A B).right a))
    (hpath : ∀ a,Relation.EqvGen (edgeConstraint (joinOpenWords A B)) a (rep (φ a)))
    (l : Ix→ℝ) (c : ℕ→List Ix→ℝ) :
    (∑ z,openEinsteinEval (openWordWithPower A p) l c z*openEinsteinEval (openWordWithPower B q) l c z)=
      evalGraph (⟨fun j=>leftComponentPower A φ p j+rightComponentPower B φ q j,
        (joinOpenWords A B).kind,fun v=>((joinOpenWords A B).slots v).map φ⟩ : TensorGraph C (V⊕W)) l c := by
  rw [←joinOpenWords_eval]
  have hw : joinOpenWords (openWordWithPower A p) (openWordWithPower B q)=wordWithPower (joinOpenWords A B) (Sum.elim p q) := rfl
  rw [hw,topologyWord_collapse (joinOpenWords A B) (Sum.elim p q) φ rep hrep hedge hpath]
  have hp : componentPower (wordWithPower (joinOpenWords A B) (Sum.elim p q)) φ=
      fun j=>leftComponentPower A φ p j+rightComponentPower B φ q j := by
    funext j
    exact joined_component_power A B p q φ j
  unfold componentGraph
  rw [hp]
  rfl
#print axioms joinOpenWords_eval
#print axioms joined_component_power
#print axioms topologyPair_factorization
end
end ChernFive
