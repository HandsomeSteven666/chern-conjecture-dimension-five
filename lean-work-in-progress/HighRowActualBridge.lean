import ActualHighRawGraph
open scoped BigOperators Matrix Topology ContDiff RealInnerProductSpace Manifold
open Filter
namespace ChernFive
noncomputable section
set_option maxHeartbeats 50000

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
