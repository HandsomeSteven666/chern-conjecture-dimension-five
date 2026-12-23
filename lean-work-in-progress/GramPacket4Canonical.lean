import GramPacket4Semantic
import GraphEncoding
namespace ChernFive.GramRadixPacket4TopologyWitness
noncomputable section
set_option maxHeartbeats 70000
set_option maxRecDepth 10000
def packetRaw (p q r : Nat) : RawGraph 3 2 :=
  ⟨fun _=>3,fun i=>#[p,q,r][i.val]!,fun i=>#[0,1,0][i.val]!,fun i=>#[0,1,1][i.val]!⟩
theorem packetRaw_eval (l : Ix→ℝ) (C : Nat→List Ix→ℝ) (v : List Nat)
    (hc : ∀ r a b,a.Perm b→C r a=C r b) :
    packetEval l C v=trace345Eval l v*evalGraph (rawTensorGraph (packetRaw (v.getD 3 0) (v.getD 4 0) (v.getD 5 0))) l C := by
  unfold packetEval
  congr 1
  let g : TensorGraph (Fin 3) (Fin 1⊕Fin 1) :=
     ⟨fun j=>v.getD (3+j.val) 0,(joinOpenWords A B).kind,fun u=>((joinOpenWords A B).slots u).map φ⟩
  let ev : Fin 2≃Fin 1⊕Fin 1 := (finSumFinEquiv (m:=1) (n:=1)).symm
  change evalGraph g l C=_
  rw [←eval_relabel g l C (Equiv.refl _) ev]
  apply eval_slot_perm _ _ _ _ _ _ _ hc
  · intro i;fin_cases i <;> rfl
  · intro i;fin_cases i <;> rfl
  · intro i;fin_cases i
    · change ([2,0,0] : List (Fin 3)).Perm [0,2,0];decide
    · change ([2,1,1] : List (Fin 3)).Perm [1,1,2];decide
theorem packetRaw_swap (p q r : Nat) (l : Ix→ℝ) (C : Nat→List Ix→ℝ)
    (hc : ∀ r a b,a.Perm b→C r a=C r b) :
    evalGraph (rawTensorGraph (packetRaw p q r)) l C=
    evalGraph (rawTensorGraph (packetRaw q p r)) l C := by
  apply raw_graph_relabel (packetRaw q p r) (packetRaw p q r) (Equiv.swap 0 1) (Equiv.swap 0 1) _ _ _ l C hc
  · intro i;fin_cases i <;> rfl
  · intro i;fin_cases i <;> rfl
  · intro i;fin_cases i <;> first | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
def packetCanonicalRaw (p q r : Nat) : RawGraph 3 2 :=
  ⟨fun _=>3,fun i=>#[min p q,r,max p q][i.val]!,fun i=>#[0,0,1][i.val]!,fun i=>#[0,1,1][i.val]!⟩
theorem packetRaw_canonical (p q r : Nat) (l : Ix→ℝ) (C : Nat→List Ix→ℝ)
    (hc : ∀ r a b,a.Perm b→C r a=C r b) :
    evalGraph (rawTensorGraph (packetRaw p q r)) l C=
      evalGraph (rawTensorGraph (packetCanonicalRaw p q r)) l C := by
  by_cases h:p≤q
  · symm
    apply raw_graph_relabel (packetRaw p q r) (packetCanonicalRaw p q r) (Equiv.swap 1 2) (Equiv.refl _) _ _ _ l C hc
    · intro i;fin_cases i <;> simp [packetRaw,packetCanonicalRaw,min_eq_left h,max_eq_right h] <;> rfl
    · intro i;fin_cases i <;> rfl
    · intro i;fin_cases i <;> first | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
  · have hq : q≤p := Nat.le_of_lt (Nat.lt_of_not_ge h)
    rw [packetRaw_swap p q r l C hc]
    symm
    apply raw_graph_relabel (packetRaw q p r) (packetCanonicalRaw p q r) (Equiv.swap 1 2) (Equiv.refl _) _ _ _ l C hc
    · intro i;fin_cases i <;> simp [packetRaw,packetCanonicalRaw,min_eq_right hq,max_eq_left hq] <;> rfl
    · intro i;fin_cases i <;> rfl
    · intro i;fin_cases i <;> first | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
theorem packetEval_canonical (l : Ix→ℝ) (C : Nat→List Ix→ℝ) (v : List Nat)
    (hc : ∀ r a b,a.Perm b→C r a=C r b) :
    packetEval l C v=trace345Eval l v*
      evalGraph (rawTensorGraph (packetCanonicalRaw (v.getD 3 0) (v.getD 4 0) (v.getD 5 0))) l C := by
  rw [packetRaw_eval l C v hc,packetRaw_canonical _ _ _ l C hc]
#print axioms packetEval_canonical
end
end ChernFive.GramRadixPacket4TopologyWitness
