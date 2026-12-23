import ChartDensityTransform
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
open scoped BigOperators RealInnerProductSpace
namespace ChernFive
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
def chartBasis (i : Ix) : Coord5 := Pi.single i 1
def ambientD (F : Coord5→H) (x : Coord5) (i : Ix) : H := fderiv ℝ F x (chartBasis i)
def chartMetric (F : Coord5→H) (x : Coord5) : Metric5 := fun i j=>⟪ambientD F x i,ambientD F x j⟫
def invChartMetric (F : Coord5→H) (x : Coord5) : Metric5 := (chartMetric F x)⁻¹
def ambientD2 (F : Coord5→H) (x : Coord5) (i j : Ix) : H := fderiv ℝ (fun y=>ambientD F y i) x (chartBasis j)
def actualΓ (F : Coord5→H) (x : Coord5) (a i j : Ix) : ℝ :=
  ∑ k, invChartMetric F x a k * ⟪ambientD F x k,ambientD2 F x i j⟫
theorem chartBasis_expansion (a : Coord5) : (∑ i,(a i) • chartBasis i)=a := by
  funext j
  simp [chartBasis,Pi.single_apply]
theorem ambientD_expand (F : Coord5→H) (x : Coord5) (a : Coord5) :
    (∑ i,a i • ambientD F x i)=fderiv ℝ F x a := by
  conv_rhs => rw [←chartBasis_expansion a]
  simp [ambientD,map_sum,map_smul]
theorem chartMetric_symm (F : Coord5→H) (x : Coord5) (i j : Ix) : chartMetric F x i j=chartMetric F x j i := real_inner_comm _ _
theorem chartMetric_quad (F : Coord5→H) (x : Coord5) (a : Coord5) :
    (∑ i,∑ j,a i*chartMetric F x i j*a j)=⟪fderiv ℝ F x a,fderiv ℝ F x a⟫ := by
  rw [←ambientD_expand]
  simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,chartMetric]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  rw [real_inner_comm (ambientD F x j) (ambientD F x i)]
  ring
theorem chartMetric_pos (F : Coord5→H) (x : Coord5) (hI:Function.Injective (fderiv ℝ F x))
    (a : Coord5) (ha:a≠0) : 0<∑ i,∑ j,a i*chartMetric F x i j*a j := by
  rw [chartMetric_quad,real_inner_self_eq_norm_sq]
  apply sq_pos_of_ne_zero
  intro hp
  exact ha (hI (by simpa using hp))
#print axioms chartMetric_pos
end
end ChernFive
