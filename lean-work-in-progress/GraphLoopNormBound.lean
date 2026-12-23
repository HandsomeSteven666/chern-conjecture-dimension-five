import GraphNetworkBound
import ResidualBounds
open scoped BigOperators
namespace ChernFive
noncomputable section
set_option maxHeartbeats 50000
set_option maxRecDepth 4000
variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev LoopEdge {n : ℕ} (L R : Fin n→V) := {e : Fin n // L e=R e}
def loopAugLeft {n : ℕ} (L R : Fin n→V) (e : Fin n) : V⊕LoopEdge L R := Sum.inl (L e)
def loopAugRight {n : ℕ} (L R : Fin n→V) (e : Fin n) : V⊕LoopEdge L R :=
  if h:L e=R e then Sum.inr ⟨e,h⟩ else Sum.inl (R e)
theorem loopAug_distinct {n : ℕ} (L R : Fin n→V) (e : Fin n) : loopAugLeft L R e≠loopAugRight L R e := by
  unfold loopAugLeft loopAugRight
  split
  · exact Sum.inl_ne_inr
  · rename_i h;intro he;exact h (Sum.inl.inj he)
def loopAugRank {n : ℕ} {L R : Fin n→V} (rank : V→ℕ) : V⊕LoopEdge L R→ℕ := Sum.elim rank (fun _=>1)
def loopAugSlots {n : ℕ} {L R : Fin n→V} (rank : V→ℕ) (slots : ∀ v,Fin (rank v)→Fin n) :
    ∀ v : V⊕LoopEdge L R,Fin (loopAugRank rank v)→Fin n
  | Sum.inl v=>slots v
  | Sum.inr e=>fun _=>e.val
theorem loopAugSlots_injective {n : ℕ} {L R : Fin n→V} (rank : V→ℕ) (slots : ∀ v,Fin (rank v)→Fin n)
    (h : ∀ v,Function.Injective (slots v)) (v : V⊕LoopEdge L R) : Function.Injective (loopAugSlots rank slots v) := by
  cases v with
  | inl v=>exact h v
  | inr e=>intro i j _;apply Fin.ext;have hi : i.val<1 := i.isLt;have hj : j.val<1 := j.isLt;omega
theorem loopAugSlots_incident {n : ℕ} (L R : Fin n→V) (rank : V→ℕ) (slots : ∀ v,Fin (rank v)→Fin n)
    (hslot : ∀ v i,v=L (slots v i)∨v=R (slots v i)) (v : V⊕LoopEdge L R) (i : Fin (loopAugRank rank v)) :
    v=loopAugLeft L R (loopAugSlots rank slots v i)∨v=loopAugRight L R (loopAugSlots rank slots v i) := by
  cases v with
  | inl v=>
    change Sum.inl v=loopAugLeft L R (slots v i)∨Sum.inl v=loopAugRight L R (slots v i)
    rcases hslot v i with h|h
    · exact Or.inl (congrArg Sum.inl h)
    · by_cases he:L (slots v i)=R (slots v i)
      · exact Or.inl (congrArg Sum.inl (h.trans he.symm))
      · exact Or.inr (by simp [loopAugRight,he,h])
  | inr e=>
    exact Or.inr (by simp [loopAugSlots,loopAugRight,e.property])
theorem loopAugSlots_left {n : ℕ} (L R : Fin n→V) (rank : V→ℕ) (slots : ∀ v,Fin (rank v)→Fin n)
    (hleft : ∀ e,∃ j,slots (L e) j=e) (e : Fin n) :
    ∃ j,loopAugSlots rank slots (loopAugLeft L R e) j=e := hleft e
def weightedLoopFactor (l : Ix→ℝ) (p : ℕ) (i : Fin 1→Ix) : ℝ := (l (i 0))^p
def oneSlotEquiv : Ix≃(Fin 1→Ix) where
  toFun i := fun _=>i
  invFun i := i 0
  left_inv _ := rfl
  right_inv i := by funext j;have h:j=0:=Fin.eq_zero j;rw [h]
theorem weightedLoopFactor_norm (l : Ix→ℝ) (p : ℕ) (hp : 1≤p) (h2 : moment l 2=1) :
    (∑ i : Fin 1→Ix,(weightedLoopFactor l p i)^2)≤1 := by
  rw [←Equiv.sum_comp oneSlotEquiv]
  change (∑ i : Ix,((l i)^p)^2)≤1
  simp_rw [←pow_mul]
  exact (le_abs_self _).trans (moment_bound l h2 (p*2) (by omega))
theorem eval_graph_frobenius_loops (n : ℕ) (G : TensorGraph (Fin n) V)
    (l : Ix→ℝ) (c : ℕ→List Ix→ℝ) (L R : Fin n→V)
    (rank : V→ℕ) (oldSlots : ∀ v,Fin (G.kind v)→Fin n) (slots : ∀ v,Fin (rank v)→Fin n)
    (ρ : ∀ v,Fin (G.kind v)→Fin (rank v))
    (hs : ∀ v,G.slots v=List.ofFn (oldSlots v)) (hρ : ∀ v,Function.Surjective (ρ v))
    (hlink : ∀ v,oldSlots v=slots v∘ρ v) (hinj : ∀ v,Function.Injective (slots v))
    (hslot : ∀ v i,v=L (slots v i)∨v=R (slots v i)) (hleft : ∀ e,∃ j,slots (L e) j=e)
    (hcount : (∑ v,rank v)+Fintype.card (LoopEdge L R)=2*n)
    (hloop : ∀ e,L e=R e→1≤G.power e) (h2 : moment l 2=1)
    (B : V→ℝ) (hB : ∀ v,0≤B v)
    (hN : ∀ v,(∑ y : Fin (G.kind v)→Ix,(c (G.kind v) (List.ofFn y))^2)≤(B v)^2) :
    |evalGraph G l c|≤∏ v,B v := by
  classical
  let L' := loopAugLeft L R;let R' := loopAugRight L R
  let n' := @loopAugRank V n L R rank
  let slots' := @loopAugSlots V n L R rank slots
  let f : ∀ v : V⊕LoopEdge L R,(Fin (n' v)→Ix)→ℝ := fun v=>
    match v with
    | Sum.inl v=>fun y=>c (G.kind v) (List.ofFn (y∘ρ v))
    | Sum.inr e=>weightedLoopFactor l (G.power e.val)
  let B' : V⊕LoopEdge L R→ℝ := Sum.elim B (fun _=>1)
  let edgeW := fun e i=>if L e=R e then 1 else (l i)^(G.power e)
  have hleft' := loopAugSlots_left L R rank slots hleft
  let w := allocatedWeight n n' slots' L' hleft' edgeW
  have hn' : ∑ v,n' v=2*n := by unfold n' loopAugRank;simp [Fintype.sum_sum_type,hcount]
  have hw : ∀ v y,|w v y|≤1 := by
    apply allocatedWeight_abs
    intro e i
    unfold edgeW
    split
    · norm_num
    · exact graph_edge_weight l h2 _ _
  have hN' (v : V⊕LoopEdge L R) : (∑ y,(f v y)^2)≤(B' v)^2 := by
    cases v with
    | inl v=>
      exact (diagonal_norm_bound _ _ (ρ v) (hρ v) (fun y=>c (G.kind v) (List.ofFn y))).trans (hN v)
    | inr e=>
      simpa [f,B'] using weightedLoopFactor_norm l (G.power e.val) (hloop e.val e.property) h2
  have hB' (v : V⊕LoopEdge L R) : 0≤B' v := by cases v <;> simp [B',hB]
  have h := weighted_network_abs n L' R' (loopAug_distinct L R) n' slots'
    (loopAugSlots_injective rank slots hinj) (loopAugSlots_incident L R rank slots hslot) hn' f w hw B' hB' hN'
  have hEval : evalGraph G l c=∑ x : Fin n→Ix,∏ v,w v (x∘slots' v)*f v (x∘slots' v) := by
    unfold evalGraph
    apply Finset.sum_congr rfl;intro x _
    rw [Finset.prod_mul_distrib,show (∏ v,w v (x∘slots' v))=∏ e,edgeW e (x e) from allocatedWeight_product n n' slots' L' hleft' edgeW x]
    have he (v : V) : c (G.kind v) ((G.slots v).map x)=f (Sum.inl v) (x∘slots' (Sum.inl v)) := by
      rw [hs v,hlink v,List.map_ofFn]
      rfl
    have hw' : (∏ e,(l (x e))^(G.power e))=(∏ e,edgeW e (x e))*(∏ e : LoopEdge L R,(l (x e.val))^(G.power e.val)) := by
      classical
      have hsub : (∏ e : LoopEdge L R,(l (x e.val))^(G.power e.val))=
          ∏ e∈Finset.univ.filter (fun e=>L e=R e),(l (x e))^(G.power e) := by
        symm
        apply Finset.prod_subtype
        intro e; simp
      have hother : (∏ e,edgeW e (x e))=
          ∏ e∈Finset.univ.filter (fun e=>L e≠R e),(l (x e))^(G.power e) := by
        rw [Finset.prod_filter]
        unfold edgeW
        apply Finset.prod_congr rfl
        intro e _;by_cases h:L e=R e <;> simp [h]
      rw [hsub,hother,Finset.prod_filter_not_mul_prod_filter]
    rw [hw',Fintype.prod_sum_type]
    simp_rw [←he]
    have hleaf : (∏ e : LoopEdge L R,f (Sum.inr e) (x∘slots' (Sum.inr e)))=∏ e : LoopEdge L R,(l (x e.val))^(G.power e.val) := rfl
    rw [hleaf]
    ring
  rw [←hEval] at h
  simpa only [B',Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.prod_const_one,mul_one] using h
#print axioms weightedLoopFactor_norm
#print axioms eval_graph_frobenius_loops
end
end ChernFive
