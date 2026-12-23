import SlotPartitionWitness
import ActualGraphComponents
import RawGraph
open scoped BigOperators Matrix Topology ContDiff RealInnerProductSpace
open Filter
namespace ChernFive
noncomputable section
set_option maxHeartbeats 45000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [CompleteSpace H]
def rawTagSlots {m n : ℕ} (G : RawGraph m n) (v : Fin n) : List ((Fin m⊕Fin m)⊕Fin 0) :=
  (((List.finRange m).filter (fun e=>G.left e=v)).map (fun e=>Sum.inl (Sum.inl e)))++
  (((List.finRange m).filter (fun e=>G.right e=v)).map (fun e=>Sum.inl (Sum.inr e)))
theorem rawTagSlots_nodup {m n : ℕ} (G : RawGraph m n) (v : Fin n) : (rawTagSlots G v).Nodup := by
  unfold rawTagSlots
  rw [List.nodup_append]
  refine ⟨((List.nodup_finRange m).filter _).map (fun _ _ h=>Sum.inl.inj (Sum.inl.inj h)),
    ((List.nodup_finRange m).filter _).map (fun _ _ h=>Sum.inr.inj (Sum.inl.inj h)),?_⟩
  rw [List.disjoint_left]
  intro s hl hr
  obtain ⟨a,_,ha⟩ := List.mem_map.mp hl
  obtain ⟨b,_,hb⟩ := List.mem_map.mp hr
  exact Sum.noConfusion (Sum.inl.inj (ha.trans hb.symm))
theorem rawTagSlots_left {m n : ℕ} (G : RawGraph m n) (v : Fin n) (e : Fin m) :
    Sum.inl (Sum.inl e)∈rawTagSlots G v ↔ G.left e=v := by
  unfold rawTagSlots
  simp [List.mem_filter,List.mem_finRange]
theorem rawTagSlots_right {m n : ℕ} (G : RawGraph m n) (v : Fin n) (e : Fin m) :
    Sum.inl (Sum.inr e)∈rawTagSlots G v ↔ G.right e=v := by
  unfold rawTagSlots
  simp [List.mem_filter,List.mem_finRange]
theorem rawTagSlots_disjoint {m n : ℕ} (G : RawGraph m n) :
    ∀ v w a,a∈rawTagSlots G v→a∈rawTagSlots G w→v=w := by
  intro v w a hv hw
  cases a with
  | inl e=>cases e with
    | inl e=>exact ((rawTagSlots_left G v e).mp hv).symm.trans ((rawTagSlots_left G w e).mp hw)
    | inr e=>exact ((rawTagSlots_right G v e).mp hv).symm.trans ((rawTagSlots_right G w e).mp hw)
  | inr a=>exact Fin.elim0 a
theorem rawTagSlots_cover {m n : ℕ} (G : RawGraph m n) : ∀ a,∃ v,a∈rawTagSlots G v := by
  intro a
  cases a with
  | inl e=>cases e with
    | inl e=>exact ⟨G.left e,(rawTagSlots_left G _ _).mpr rfl⟩
    | inr e=>exact ⟨G.right e,(rawTagSlots_right G _ _).mpr rfl⟩
  | inr a=>exact Fin.elim0 a
theorem rawTagSlots_length {m n : ℕ} (G : RawGraph m n) (v : Fin n) :
    (rawTagSlots G v).length=(rawSlots G v).length := by simp [rawTagSlots,rawSlots]
theorem rawTagSlots_forget {m n : ℕ} (G : RawGraph m n) (v : Fin n) :
    (rawTagSlots G v).map forgetEdgeTag=(rawSlots G v).map Sum.inl := by
  simp [rawTagSlots,rawSlots,forgetEdgeTag,List.map_map,Function.comp_def]
def rawActualSlotEquiv {m n : ℕ} (G : RawGraph m n) (r : Fin n→ℕ)
    (hr : ∀ v,2+r v=(rawSlots G v).length) : (Σ v,Fin (2+r v))≃((Fin m⊕Fin m)⊕Fin 0) :=
  listSlotEquiv (rawTagSlots G) (fun v=>2+r v) (fun v=>(hr v).trans (rawTagSlots_length G v).symm)
    (rawTagSlots_nodup G) (rawTagSlots_disjoint G) (rawTagSlots_cover G)
theorem rawActualSlotEquiv_list {m n : ℕ} (G : RawGraph m n) (r : Fin n→ℕ)
    (hr : ∀ v,2+r v=(rawSlots G v).length) (v : Fin n) :
    List.ofFn (fun i=>forgetEdgeTag (rawActualSlotEquiv G r hr ⟨v,i⟩))=(rawSlots G v).map Sum.inl := by
  change List.ofFn (forgetEdgeTag ∘ (fun i : Fin (2+r v)=>rawActualSlotEquiv G r hr ⟨v,i⟩))=(rawSlots G v).map Sum.inl
  rw [←List.map_ofFn]
  rw [←rawTagSlots_forget]
  apply congrArg (List.map forgetEdgeTag)
  unfold rawActualSlotEquiv
  exact listSlotEquiv_list (rawTagSlots G) (fun v=>2+r v) _ _ _ _ v
def rawClosedOpen {m n : ℕ} (G : RawGraph m n) : OpenGraph (Fin m) (Fin n) (Fin 0) where
  intPower := G.power
  freePower := Fin.elim0
  kind := G.kind
  slots v := (rawSlots G v).map Sum.inl
theorem rawClosedOpen_eval {m n : ℕ} (G : RawGraph m n) (l : Ix→ℝ) (c : ℕ→List Ix→ℝ) :
    openEval (rawClosedOpen G) l c tuple0=evalGraph (rawTensorGraph G) l c := by
  unfold openEval openWeight openCore rawClosedOpen evalGraph rawTensorGraph
  simp [List.map_map,Function.comp_def]
theorem actual_raw_graph_principal {m n : ℕ} (G : RawGraph m n) (r : Fin n→ℕ)
    (hr : ∀ v,2+r v=(rawSlots G v).length) (hkind : ∀ v,G.kind v=2+r v) (hR : ∀ v,r v=1∨r v=2)
    (d : List ℕ) (c : ℝ) (F ν : Coord5→H) (x : Coord5) (hdim : Module.finrank ℝ H=7)
    (hF : ∀ᶠ y in 𝓝 x,ContDiffAt ℝ ∞ F y) (hI : ∀ᶠ y in 𝓝 x,Function.Injective (fderiv ℝ F y))
    (hS : ∀ᶠ y in 𝓝 x,⟪F y,F y⟫=1) (hν : smoothLocalNormal F ν x)
    (hgi : ∀ a b,invChartMetric F x a b=kd a b) (l : Ix→ℝ) (hl : ∀ a b,shape2 F ν x a b=shape l a b) :
    actualWeightedOpenGraph r (rawActualSlotEquiv G r hr) G.power Fin.elim0 d c F ν x tuple0=
      traceProduct (fun i=>c*l i) d * evalGraph (rawTensorGraph G) (fun i=>c*l i)
        (actualComponent (scaledT c (shape3 F ν x)) (symFourth (scaledU c (shape4 F ν x)))) := by
  rw [←rawClosedOpen_eval]
  apply actualWeightedOpenGraph_principal r (rawActualSlotEquiv G r hr) (rawClosedOpen G) d c F ν x hI.self_of_nhds hgi l hl
  · exact rawActualSlotEquiv_list G r hr
  · intro v i
    rw [show (rawClosedOpen G).kind v=2+r v from hkind v]
    exact normalizedSymJet_actualComponent c F ν x hdim hF hI hS hν (r v) (hR v) i
theorem actual_raw_scalar_principal {m n : ℕ} (G : RawGraph m n) (r : Fin n→ℕ)
    (hr : ∀ v,2+r v=(rawSlots G v).length) (hkind : ∀ v,G.kind v=2+r v) (hR : ∀ v,r v=1∨r v=2)
    (d : List ℕ) (c : ℝ) (he : Even (d.sum+(∑ e,G.power e)+n))
    (F ν : Coord5→H) (x : Coord5) (hdim : Module.finrank ℝ H=7)
    (hF : ∀ᶠ y in 𝓝 x,ContDiffAt ℝ ∞ F y) (hI : ∀ᶠ y in 𝓝 x,Function.Injective (fderiv ℝ F y))
    (hS : ∀ᶠ y in 𝓝 x,⟪F y,F y⟫=1) (hν : smoothLocalNormal F ν x)
    (hgi : ∀ a b,invChartMetric F x a b=kd a b) (l : Ix→ℝ) (hl : ∀ a b,shape2 F ν x a b=shape l a b) :
    (actualScalarGraphRule r (rawActualSlotEquiv G r hr) G.power d c (by simpa using he)).value F ν x=
      traceProduct (fun i=>c*l i) d * evalGraph (rawTensorGraph G) (fun i=>c*l i)
        (actualComponent (scaledT c (shape3 F ν x)) (symFourth (scaledU c (shape4 F ν x)))) := by
  have h := actual_raw_graph_principal G r hr hkind hR d c F ν x hdim hF hI hS hν hgi l hl
  unfold actualWeightedOpenGraph at h
  rw [slotMatrices_empty] at h
  exact h
#print axioms rawActualSlotEquiv_list
#print axioms actual_raw_graph_principal
#print axioms actual_raw_scalar_principal
end
end ChernFive
