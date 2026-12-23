import ActualRawGraph
import GraphLoopNormBound
open scoped BigOperators
namespace ChernFive
noncomputable section
set_option maxHeartbeats 50000
variable {m n : ℕ} (G : RawGraph m n)
abbrev Incident (v : Fin n) := {e : Fin m // G.left e=v∨G.right e=v}
noncomputable instance incidentFintype (v : Fin n) : Fintype (Incident G v) := inferInstance
def incidentRank (v : Fin n) := Fintype.card (Incident G v)
def incidentIndex (v : Fin n) : Fin (incidentRank G v) ≃ Incident G v := (Fintype.equivFin _).symm
def incidentSlot (v : Fin n) (i : Fin (incidentRank G v)) : Fin m := (incidentIndex G v i).val
theorem incidentSlot_inj (v : Fin n) : Function.Injective (incidentSlot G v) := by
  intro i j h
  exact (incidentIndex G v).injective (Subtype.ext h)
theorem incidentSlot_cover (v : Fin n) (e : Fin m) (he : G.left e=v∨G.right e=v) :
    ∃ i,incidentSlot G v i=e := by
  obtain ⟨i,hi⟩ := (incidentIndex G v).surjective ⟨e,he⟩
  exact ⟨i,congrArg Subtype.val hi⟩
theorem incidentSlot_incident (v : Fin n) (i : Fin (incidentRank G v)) :
    v=G.left (incidentSlot G v i)∨v=G.right (incidentSlot G v i) :=
  ((incidentIndex G v i).property).elim (fun h=>Or.inl h.symm) (fun h=>Or.inr h.symm)
abbrev RawIncidentUnion := (Σ v, Incident G v) ⊕ LoopEdge G.left G.right
def rawIncidentTo : RawIncidentUnion G→Fin m⊕Fin m
  | .inl ⟨v,e⟩ => if G.left e.val=v then .inl e.val else .inr e.val
  | .inr e => .inr e.val
def rawIncidentFrom : Fin m⊕Fin m→RawIncidentUnion G
  | .inl e => .inl ⟨G.left e,⟨e,Or.inl rfl⟩⟩
  | .inr e => if h:G.left e=G.right e then .inr ⟨e,h⟩ else .inl ⟨G.right e,⟨e,Or.inr rfl⟩⟩
def rawIncidentEquiv : RawIncidentUnion G≃Fin m⊕Fin m where
  toFun := rawIncidentTo G
  invFun := rawIncidentFrom G
  left_inv := by
    rintro (⟨v,⟨e,he⟩⟩|⟨e,he⟩)
    · by_cases hl:G.left e=v
      · subst v; simp [rawIncidentTo,rawIncidentFrom]
      · have hr:G.right e=v := he.resolve_left hl
        subst v
        simp [rawIncidentTo,rawIncidentFrom,hl]
    · simp [rawIncidentTo,rawIncidentFrom,he]
  right_inv := by
    rintro (e|e)
    · simp [rawIncidentTo,rawIncidentFrom]
    · by_cases he:G.left e=G.right e <;> simp [rawIncidentTo,rawIncidentFrom,he]
theorem incidentRank_count :
    (∑ v,incidentRank G v)+Fintype.card (LoopEdge G.left G.right)=2*m := by
  have h := Fintype.card_congr (rawIncidentEquiv G)
  simpa [incidentRank,Fintype.card_sum,Fintype.card_sigma,two_mul] using h
theorem rawSlots_mem_incident (v : Fin n) (e : Fin m) :
    e∈rawSlots G v ↔ G.left e=v∨G.right e=v := by
  unfold rawSlots
  simp [List.mem_filter,List.mem_finRange]
def oldRawSlot (h : ∀ v,G.kind v=(rawSlots G v).length) (v : Fin n) (i : Fin (G.kind v)) : Fin m :=
  (rawSlots G v).get ((finCongr (h v)) i)
theorem oldRawSlot_list (h : ∀ v,G.kind v=(rawSlots G v).length) (v : Fin n) :
    rawSlots G v=List.ofFn (oldRawSlot G h v) := by
  apply List.ext_get
  · simp [h]
  · intro i hi hj
    simp [oldRawSlot,List.getElem_ofFn]
theorem oldRawSlot_member (h : ∀ v,G.kind v=(rawSlots G v).length) (v : Fin n) (i : Fin (G.kind v)) :
    oldRawSlot G h v i∈rawSlots G v := List.get_mem _ _
def oldRawIncident (h : ∀ v,G.kind v=(rawSlots G v).length) (v : Fin n) (i : Fin (G.kind v)) : Incident G v :=
  ⟨oldRawSlot G h v i,(rawSlots_mem_incident G v _).mp (oldRawSlot_member G h v i)⟩
def rawSlotCollapse (h : ∀ v,G.kind v=(rawSlots G v).length) (v : Fin n) (i : Fin (G.kind v)) :
    Fin (incidentRank G v) := (incidentIndex G v).symm (oldRawIncident G h v i)
theorem rawSlotCollapse_link (h : ∀ v,G.kind v=(rawSlots G v).length) (v : Fin n) :
    oldRawSlot G h v=incidentSlot G v∘rawSlotCollapse G h v := by
  funext i
  simp [incidentSlot,rawSlotCollapse,oldRawIncident]
theorem rawSlotCollapse_surj (h : ∀ v,G.kind v=(rawSlots G v).length) (v : Fin n) :
    Function.Surjective (rawSlotCollapse G h v) := by
  intro j
  let e := (incidentIndex G v j).val
  have he : e∈rawSlots G v := (rawSlots_mem_incident G v e).mpr (incidentIndex G v j).property
  rw [oldRawSlot_list G h v,List.mem_ofFn] at he
  obtain ⟨i,hi⟩ := he
  have hh : oldRawIncident G h v i=incidentIndex G v j := Subtype.ext hi
  exact ⟨i,by simp [rawSlotCollapse,hh]⟩
theorem raw_graph_frobenius_loops (h : ∀ v,G.kind v=(rawSlots G v).length)
    (l : Ix→ℝ) (c : ℕ→List Ix→ℝ) (hloop : ∀ e,G.left e=G.right e→1≤G.power e)
    (h2 : moment l 2=1) (B : Fin n→ℝ) (hB : ∀ v,0≤B v)
    (hN : ∀ v,(∑ y : Fin (G.kind v)→Ix,(c (G.kind v) (List.ofFn y))^2)≤(B v)^2) :
    |evalGraph (rawTensorGraph G) l c|≤∏ v,B v := by
  exact eval_graph_frobenius_loops m (rawTensorGraph G) l c G.left G.right (incidentRank G)
    (oldRawSlot G h) (incidentSlot G) (rawSlotCollapse G h) (oldRawSlot_list G h)
    (rawSlotCollapse_surj G h) (rawSlotCollapse_link G h) (incidentSlot_inj G)
    (incidentSlot_incident G) (fun e=>incidentSlot_cover G (G.left e) e (Or.inl rfl))
    (incidentRank_count G) hloop h2 B hB hN
#print axioms rawIncidentEquiv
#print axioms raw_graph_frobenius_loops
end
end ChernFive
