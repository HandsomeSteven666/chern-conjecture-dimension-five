import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory
namespace ChernFive
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
theorem mean_const (a : ℝ) : (∫ _x : Ω,a ∂μ)=a := by simp
#print axioms mean_const
end
end ChernFive
