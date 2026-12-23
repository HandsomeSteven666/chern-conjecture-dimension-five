import Moments
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian

open Set Filter MeasureTheory
open scoped Topology BigOperators Matrix
namespace ChernFive
set_option maxRecDepth 6000
set_option maxHeartbeats 600000

abbrev Coord5 := Ix→ℝ
abbrev Metric5 := Matrix Ix Ix ℝ
abbrev MetricField := Coord5→Metric5
abbrev Field := Coord5→ℝ
noncomputable def volumeDensity (G : Metric5):ℝ:=Real.sqrt G.det
-- Metric Gram matrix under an actual coordinate derivative J: pullback.
noncomputable def metricPullback (G J:Matrix Ix Ix ℝ):Matrix Ix Ix ℝ:=J.transpose*G*J

theorem density_coordinate_transform (G J:Metric5) (hG:0≤Matrix.det G):
    volumeDensity (metricPullback G J)=|Matrix.det J| * volumeDensity G:=by
  unfold volumeDensity metricPullback
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  have he:Matrix.det J*Matrix.det G*Matrix.det J=(Matrix.det J)^2*Matrix.det G:=by ring
  rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

-- A covector transforms by the transpose Jacobian, and a vector by J;
-- their contraction is invariant under inverse coordinate transforms.
theorem covector_vector_pair_natural (J:Metric5) (v w:Coord5) :
    (∑ i,(∑ j,J j i*w j)*v i)=∑ j,w j*(∑ i,J j i*v i):=by
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  ring

noncomputable def jacobianMatrix (L:Coord5→L[ℝ]Coord5):Matrix Ix Ix ℝ:=LinearMap.toMatrix' L.toLinearMap

theorem jacobianMatrix_det (L:Coord5→L[ℝ]Coord5):
    Matrix.det (jacobianMatrix L)=L.det:=LinearMap.det_toMatrix' L.toLinearMap

-- The true Mathlib coordinate change-of-variables formula supplies the
-- volume-measure compatibility on overlap sets. No absolute determinant
-- weight is added as a new analytical assumption.
theorem riemannian_volume_change_of_variables {f:Coord5→Coord5} {f':Coord5→Coord5→L[ℝ]Coord5}
    {S:Set Coord5} (hS:MeasurableSet S)
    (hf:∀ x∈S,HasFDerivWithinAt f (f' x) S x) (hinj:InjOn f S)
    (g gnew:MetricField) (F:Field)
    (hpull:∀ x∈S,gnew x=metricPullback (g (f x)) (jacobianMatrix (f' x)))
    (hG:∀ x∈S,0≤Matrix.det (g (f x))) :
    (∫ y in f '' S,F y*volumeDensity (g y))=
      ∫ x in S,F (f x)*volumeDensity (gnew x):=by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS hf hinj]
  apply setIntegral_congr_fun hS
  intro x hx
  change |(f' x).det| • (F (f x)*volumeDensity (g (f x)))=F (f x)*volumeDensity (gnew x)
  rw [hpull x hx,density_coordinate_transform _ _ (hG x hx),jacobianMatrix_det,smul_eq_mul]
  ring

#print axioms riemannian_volume_change_of_variables
#print axioms density_coordinate_transform
#print axioms covector_vector_pair_natural
end ChernFive
