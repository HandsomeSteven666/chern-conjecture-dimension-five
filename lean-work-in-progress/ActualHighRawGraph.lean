import ActualRawGraph
import ActualHighGraphComponents
import HighRawDataBridge
open scoped BigOperators Matrix Topology ContDiff RealInnerProductSpace Manifold
open Filter
namespace ChernFive
noncomputable section
set_option maxHeartbeats 50000
set_option maxRecDepth 3500
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [CompleteSpace H]
theorem actual_high_raw_graph_principal {m n : ℕ} (G : RawGraph m n) (r : Fin n→ℕ)
    (hr : ∀ v,2+r v=(rawSlots G v).length) (hkind : ∀ v,G.kind v=2+r v) (hR : ∀ v,r v=1∨r v=2∨r v=3)
    (d : List ℕ) (c : ℝ) (F ν : Coord5→H) (x : Coord5) (hdim : Module.finrank ℝ H=7)
    (hF : ∀ᶠ y in 𝓝 x,ContDiffAt ℝ ∞ F y) (hI : ∀ᶠ y in 𝓝 x,Function.Injective (fderiv ℝ F y))
    (hS : ∀ᶠ y in 𝓝 x,⟪F y,F y⟫=1) (hν : smoothLocalNormal F ν x)
    (hgi : ∀ a b,invChartMetric F x a b=kd a b) (l : Ix→ℝ) (hl : ∀ a b,shape2 F ν x a b=shape l a b) :
    actualWeightedOpenGraph r (rawActualSlotEquiv G r hr) G.power Fin.elim0 d c F ν x tuple0=
      traceProduct (fun i=>c*l i) d * evalGraph (rawTensorGraph G) (fun i=>c*l i)
        (highActualComponent (scaledT c (shape3 F ν x)) (symFourth (scaledU c (shape4 F ν x))) (normalizedSymJet c F ν 3 x)) := by
  rw [←rawClosedOpen_eval]
  apply actualWeightedOpenGraph_principal r (rawActualSlotEquiv G r hr) (rawClosedOpen G) d c F ν x hI.self_of_nhds hgi l hl
  · exact rawActualSlotEquiv_list G r hr
  · intro v i
    rw [show (rawClosedOpen G).kind v=2+r v from hkind v]
    exact normalizedSymJet_highActualComponent c F ν x hdim hF hI hS hν (r v) (hR v) i
theorem actual_high_raw_scalar_principal {m n : ℕ} (G : RawGraph m n) (r : Fin n→ℕ)
    (hr : ∀ v,2+r v=(rawSlots G v).length) (hkind : ∀ v,G.kind v=2+r v) (hR : ∀ v,r v=1∨r v=2∨r v=3)
    (d : List ℕ) (c : ℝ) (he : Even (d.sum+(∑ e,G.power e)+n))
    (F ν : Coord5→H) (x : Coord5) (hdim : Module.finrank ℝ H=7)
    (hF : ∀ᶠ y in 𝓝 x,ContDiffAt ℝ ∞ F y) (hI : ∀ᶠ y in 𝓝 x,Function.Injective (fderiv ℝ F y))
    (hS : ∀ᶠ y in 𝓝 x,⟪F y,F y⟫=1) (hν : smoothLocalNormal F ν x)
    (hgi : ∀ a b,invChartMetric F x a b=kd a b) (l : Ix→ℝ) (hl : ∀ a b,shape2 F ν x a b=shape l a b) :
    (actualScalarGraphRule r (rawActualSlotEquiv G r hr) G.power d c (by simpa using he)).value F ν x=
      traceProduct (fun i=>c*l i) d * evalGraph (rawTensorGraph G) (fun i=>c*l i)
        (highActualComponent (scaledT c (shape3 F ν x)) (symFourth (scaledU c (shape4 F ν x))) (normalizedSymJet c F ν 3 x)) := by
  have h := actual_high_raw_graph_principal G r hr hkind hR d c F ν x hdim hF hI hS hν hgi l hl
  unfold actualWeightedOpenGraph at h
  rw [slotMatrices_empty] at h
  exact h
#print axioms actual_high_raw_scalar_principal
end
end ChernFive
