import ImmersionMetricPositive
import Mathlib.Analysis.Calculus.FDeriv.Comp
open scoped BigOperators Matrix RealInnerProductSpace
namespace ChernFive
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 250000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
def jacMatrix (φ : Coord5→Coord5) (x : Coord5) : Metric5 := jacobianMatrix (fderiv ℝ φ x)
theorem jacMatrix_apply (φ : Coord5→Coord5) (x : Coord5) (i j : Ix) :
    jacMatrix φ x i j= (fderiv ℝ φ x (chartBasis j)) i := by
  simp [jacMatrix,jacobianMatrix,LinearMap.toMatrix',chartBasis]
theorem ambientD_change (F : Coord5→H) (φ : Coord5→Coord5) (x : Coord5)
    (hF : DifferentiableAt ℝ F (φ x)) (hφ : DifferentiableAt ℝ φ x) (i : Ix) :
    ambientD (F∘φ) x i=∑ j,jacMatrix φ x j i • ambientD F (φ x) j := by
  unfold ambientD
  rw [fderiv_comp x hF hφ]
  change fderiv ℝ F (φ x) (fderiv ℝ φ x (chartBasis i)) = _
  rw [←ambientD_expand]
  apply Finset.sum_congr rfl;intro j _
  rw [jacMatrix_apply];rfl
theorem chartMetric_change (F : Coord5→H) (φ : Coord5→Coord5) (x : Coord5)
    (hF : DifferentiableAt ℝ F (φ x)) (hφ : DifferentiableAt ℝ φ x) :
    chartMetric (F∘φ) x=metricPullback (chartMetric F (φ x)) (jacMatrix φ x) := by
  ext i j
  change ⟪ambientD (F∘φ) x i,ambientD (F∘φ) x j⟫ = _
  rw [ambientD_change F φ x hF hφ,ambientD_change F φ x hF hφ]
  simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,metricPullback,Matrix.mul_apply,Matrix.transpose_apply,chartMetric]
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl;intro a _
  apply Finset.sum_congr rfl;intro c _
  rw [real_inner_comm (ambientD F (φ x) a) (ambientD F (φ x) c)]
  ring
theorem chartDensity_change (F : Coord5→H) (φ : Coord5→Coord5) (x : Coord5)
    [FiniteDimensional ℝ H]
    (hF : DifferentiableAt ℝ F (φ x)) (hφ : DifferentiableAt ℝ φ x) (hI:Function.Injective (fderiv ℝ F (φ x))) :
    volumeDensity (chartMetric (F∘φ) x)=|(fderiv ℝ φ x).det| *volumeDensity (chartMetric F (φ x)) := by
  rw [chartMetric_change F φ x hF hφ,density_coordinate_transform _ _ (chartMetric_det_positive F (φ x) hI).le,jacMatrix,jacobianMatrix_det]
#print axioms chartMetric_change
#print axioms chartDensity_change
end
end ChernFive
