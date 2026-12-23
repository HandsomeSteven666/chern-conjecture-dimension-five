import ActualHighRawGraph
open scoped BigOperators Matrix Topology ContDiff RealInnerProductSpace Manifold
open Filter
namespace ChernFive
noncomputable section
set_option maxHeartbeats 50000
theorem filter_finRange_get_length {α : Type*} (xs : List α) (p : α→Bool) :
    ((List.finRange xs.length).filter (fun i=>p (xs.get i))).length=(xs.filter p).length := by
  have h := List.ofFn_get xs
  rw [List.ofFn_eq_map] at h
  calc
    _ = ((((List.finRange xs.length).map xs.get).filter p)).length := by
      rw [List.filter_map,List.length_map];rfl
    _ = _ := by rw [h]
theorem highRowRaw_valence (g : HighGraphRow) (h : highGraphCheck g=true) (v : Fin g.kinds.length) :
    (rawSlots (highRowRaw g h) v).length=(highRowRaw g h).kind v := by
  have hl (e : Fin g.edges.length) : ((highRowRaw g h).left e=v) ↔ (g.edges.get e).1=v.val := by
    rw [←Fin.val_inj]
    simp [highRowRaw,rawOfCode,highRowCode,List.getD,e.isLt]
  have hr (e : Fin g.edges.length) : ((highRowRaw g h).right e=v) ↔ (g.edges.get e).2.1=v.val := by
    rw [←Fin.val_inj]
    simp [highRowRaw,rawOfCode,highRowCode,List.getD,e.isLt]
  unfold rawSlots
  rw [List.length_append]
  have hL : (fun e : Fin g.edges.length=>decide ((highRowRaw g h).left e=v))=
     (fun e=>decide ((g.edges.get e).1=v.val)) := by funext e;simp only [hl e]
  have hR : (fun e : Fin g.edges.length=>decide ((highRowRaw g h).right e=v))=
     (fun e=>decide ((g.edges.get e).2.1=v.val)) := by funext e;simp only [hr e]
  rw [hL,hR,filter_finRange_get_length g.edges (fun e=>decide (e.1=v.val)),
    filter_finRange_get_length g.edges (fun e=>decide (e.2.1=v.val))]
  exact (highGraphCheck_sound g h).2.2.2.1 v.val v.isLt
def highRowOrder (g : HighGraphRow) (h : highGraphCheck g=true) (v : Fin g.kinds.length) : ℕ :=
  (highRowRaw g h).kind v-2
theorem highRowOrder_kind (g : HighGraphRow) (h : highGraphCheck g=true) (v : Fin g.kinds.length) :
    (highRowRaw g h).kind v=2+highRowOrder g h v := by
  have hh := highRowRaw_kind g h v
  unfold highRowOrder
  omega
theorem highRowOrder_arity (g : HighGraphRow) (h : highGraphCheck g=true) (v : Fin g.kinds.length) :
    2+highRowOrder g h v=(rawSlots (highRowRaw g h) v).length :=
  (highRowOrder_kind g h v).symm.trans (highRowRaw_valence g h v).symm
theorem highRowOrder_range (g : HighGraphRow) (h : highGraphCheck g=true) (v : Fin g.kinds.length) :
    highRowOrder g h v=1∨highRowOrder g h v=2∨highRowOrder g h v=3 := by
  have hh := highRowRaw_kind g h v
  unfold highRowOrder
  omega
theorem highRowRaw_power_sum (g : HighGraphRow) (h : highGraphCheck g=true) :
    (∑ e,(highRowRaw g h).power e)=(g.edges.map (fun e=>e.2.2)).sum := by
  rw [←List.sum_ofFn]
  have he : (highRowRaw g h).power=(fun e=>(g.edges.get e).2.2) := by
    funext e
    simp [highRowRaw,rawOfCode,highRowCode,List.getD,e.isLt]
  rw [he,List.ofFn_eq_map]
  have hh := List.ofFn_get g.edges
  rw [List.ofFn_eq_map] at hh
  simpa only [List.map_map,Function.comp_def] using congrArg (fun xs : List (ℕ×ℕ×ℕ)=> (xs.map (fun e=>e.2.2)).sum) hh
theorem highRowRaw_sign (g : HighGraphRow) (h : highGraphCheck g=true) (hp : highRowSignEven g=true) :
    Even (g.traces.sum+(∑ e,(highRowRaw g h).power e)+g.kinds.length) := by
  rw [highRowRaw_power_sum]
  unfold highRowSignEven at hp
  simp only [decide_eq_true_eq] at hp
  refine ⟨(g.traces.sum+(g.edges.map (fun e=>e.2.2)).sum+g.kinds.length)/2,?_⟩
  omega
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [CompleteSpace H]
def highRowScalarRule (g : HighGraphRow) (h : highGraphCheck g=true) (hp : highRowSignEven g=true)
    (c : ℝ) : LocalGeomRule H ℝ :=
  actualScalarGraphRule (highRowOrder g h)
     (rawActualSlotEquiv (highRowRaw g h) (highRowOrder g h) (highRowOrder_arity g h))
     (highRowRaw g h).power g.traces c (by simpa using highRowRaw_sign g h hp)
theorem highRowScalarRule_principal (g : HighGraphRow) (h : highGraphCheck g=true) (hp : highRowSignEven g=true)
    (c : ℝ) (F ν : Coord5→H) (x : Coord5) (hdim : Module.finrank ℝ H=7)
    (hF : ∀ᶠ y in 𝓝 x,ContDiffAt ℝ ∞ F y) (hI : ∀ᶠ y in 𝓝 x,Function.Injective (fderiv ℝ F y))
    (hS : ∀ᶠ y in 𝓝 x,⟪F y,F y⟫=1) (hν : smoothLocalNormal F ν x)
    (hgi : ∀ a b,invChartMetric F x a b=kd a b) (l : Ix→ℝ) (hl : ∀ a b,shape2 F ν x a b=shape l a b) :
    (highRowScalarRule (H:=H) g h hp c).value F ν x=
      traceProduct (fun i=>c*l i) g.traces * evalGraph (rawTensorGraph (highRowRaw g h)) (fun i=>c*l i)
        (highActualComponent (scaledT c (shape3 F ν x)) (symFourth (scaledU c (shape4 F ν x))) (normalizedSymJet c F ν 3 x)) :=
  actual_high_raw_scalar_principal (highRowRaw g h) (highRowOrder g h)
    (highRowOrder_arity g h) (highRowOrder_kind g h) (highRowOrder_range g h)
    g.traces c (highRowRaw_sign g h hp) F ν x hdim hF hI hS hν hgi l hl
#print axioms highRowScalarRule_principal
#print axioms highRowRaw_valence
#print axioms highRowOrder_arity
#print axioms highRowRaw_sign
end
end ChernFive
