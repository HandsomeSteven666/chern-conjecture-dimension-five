import GramRadixPacket4TopologyWitness
import GramRadixPacket4Fast
import MixedRadixSound
import ResidualBounds
open scoped BigOperators
namespace ChernFive.GramRadixPacket4TopologyWitness
open ChernFive.GramRadixPacket4
noncomputable section
set_option maxHeartbeats 100000
set_option maxRecDepth 10000
def trace345Eval (l : Ix→ℝ) (v : List Nat) : ℝ :=
  (moment l 3)^(v.getD 0 0)*(moment l 4)^(v.getD 1 0)*(moment l 5)^(v.getD 2 0)
def trace345Key (d : List Nat) : List Nat := [d.count 3,d.count 4,d.count 5]
theorem trace345Eval_key (l : Ix→ℝ) (d : List Nat) (h : ∀ r∈d,r=3∨r=4∨r=5) :
    trace345Eval l (trace345Key d)=traceProduct l d := by
  induction d with
  | nil=>simp [trace345Eval,trace345Key,traceProduct]
  | cons a d ih=>
    have hd : ∀ r∈d,r=3∨r=4∨r=5 := fun r hr=>h r (by simp [hr])
    have ha := h a (by simp)
    have H := ih hd
    rcases ha with h3|h4|h5
    · subst a
      simp [trace345Eval,trace345Key,traceProduct,List.count_cons,pow_succ] at H ⊢
      rw [←H];ring
    · subst a
      simp [trace345Eval,trace345Key,traceProduct,List.count_cons,pow_succ] at H ⊢
      rw [←H];ring
    · subst a
      simp [trace345Eval,trace345Key,traceProduct,List.count_cons,pow_succ] at H ⊢
      rw [←H];ring
def leftKey (d : List Nat) (p : Fin 3→Nat) : List Nat := trace345Key d++mappedPowerList leftMapped p
def rightKey (d : List Nat) (p : Fin 3→Nat) : List Nat := trace345Key d++mappedPowerList rightMapped p
def packetEval (l : Ix→ℝ) (C : Nat→List Ix→ℝ) (v : List Nat) : ℝ :=
  trace345Eval l v*evalGraph (⟨fun j=>v.getD (3+j.val) 0,
    (joinOpenWords A B).kind,fun u=>((joinOpenWords A B).slots u).map φ⟩ : TensorGraph (Fin 3) (Fin 1⊕Fin 1)) l C
theorem packetKey_trace (l : Ix→ℝ) (d e : List Nat) (p q : Fin 3→Nat) :
    trace345Eval l (radixAdd (leftKey d p) (rightKey e q))=
      trace345Eval l (trace345Key d)*trace345Eval l (trace345Key e) := by
  simp [trace345Eval,trace345Key,leftKey,rightKey,radixAdd,pow_add]
  ring
theorem packetKey_power (d e : List Nat) (p q : Fin 3→Nat) (j : Fin 3) :
    (radixAdd (leftKey d p) (rightKey e q)).getD (3+j.val) 0 =
      leftComponentPower A φ p j+rightComponentPower B φ q j := by
  have hl := mappedPowerList_get leftMapped p j
  have hr := mappedPowerList_get rightMapped q j
  change (mappedPowerList leftMapped p).getD j.val 0=leftComponentPower A φ p j at hl
  change (mappedPowerList rightMapped q).getD j.val 0=rightComponentPower B φ q j at hr
  rw [←hl,←hr]
  fin_cases j <;> rfl
theorem packetKey_semantics (l : Ix→ℝ) (C : Nat→List Ix→ℝ)
    (d e : List Nat) (p q : Fin 3→Nat)
    (hd : ∀ r∈d,r=3∨r=4∨r=5) (he : ∀ r∈e,r=3∨r=4∨r=5) :
    packetEval l C (radixAdd (leftKey d p) (rightKey e q))=
      ∑ z,(traceProduct l d*openEinsteinEval (openWordWithPower A p) l C z)*
        (traceProduct l e*openEinsteinEval (openWordWithPower B q) l C z) := by
  unfold packetEval
  rw [packetKey_trace,trace345Eval_key l d hd,trace345Eval_key l e he]
  have hp : (fun j : Fin 3=>(radixAdd (leftKey d p) (rightKey e q)).getD (3+j.val) 0)=
      (fun j=>leftComponentPower A φ p j+rightComponentPower B φ q j) := funext (packetKey_power d e p q)
  rw [hp,←allPowerPairs p q l C,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  ring
theorem exact_packet_sparse_eval (l : Ix→ℝ) (C : Nat→List Ix→ℝ) :
    intSum (fun i=>packetEval l C (radixDecode bases i)) result=
      radixTermSum (packetEval l C) (originalRadixProduct origX origY) :=
  sparseRadixProductCheckFast_sound _ _ _ _ _ _ _ _ _ checkedFast
#print axioms packetKey_semantics
#print axioms exact_packet_sparse_eval
end
end ChernFive.GramRadixPacket4TopologyWitness
