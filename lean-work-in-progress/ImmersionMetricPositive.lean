import ImmersionMetric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
open scoped BigOperators Matrix RealInnerProductSpace
namespace ChernFive
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 300000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
theorem chartMetric_det_nonzero (F : Coord5→H) (x : Coord5) (hI:Function.Injective (fderiv ℝ F x)) :
    (chartMetric F x).det≠0 := by
  classical
  have hi : Function.Injective (chartMetric F x).mulVec := by
    intro a b hab
    have hzero : (chartMetric F x).mulVec (a-b)=0 := by rw [Matrix.mulVec_sub,hab,sub_self]
    by_contra hn
    have hne : a-b≠0:=sub_ne_zero.mpr hn
    have hp:=chartMetric_pos F x hI (a-b) hne
    have hh : (∑ i,∑ j,(a-b) i * chartMetric F x i j * (a-b) j)=∑ i,(a-b) i*((chartMetric F x).mulVec (a-b)) i := by
      apply Finset.sum_congr rfl;intro i _
      unfold Matrix.mulVec dotProduct
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl;intro j _;ring
    rw [hh,hzero] at hp
    simpa using hp
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (chartMetric F x)).mp (Matrix.mulVec_injective_iff_isUnit.mp hi))
theorem chartMetric_det_positive (F : Coord5→H) (x : Coord5) (hI:Function.Injective (fderiv ℝ F x)) :
    0<(chartMetric F x).det := by
  classical
  let L := (fderiv ℝ F x).toLinearMap
  let S := LinearMap.range L
  have hdim : Module.finrank ℝ S=5 := by
    rw [←(LinearEquiv.ofInjective L hI).finrank_eq]
    simp [Coord5,Ix]
  let B := (stdOrthonormalBasis ℝ S).reindex (finCongr hdim)
  let u (i:Ix) : S := ⟨ambientD F x i,⟨chartBasis i,rfl⟩⟩
  let K : Metric5 := fun i j=>⟪B i,u j⟫
  have hG : chartMetric F x=K.transpose*K := by
    ext i j
    change ⟪ambientD F x i,ambientD F x j⟫=∑ k,⟪B k,u i⟫*⟪B k,u j⟫
    change ⟪u i,u j⟫=_
    have h := (B.sum_inner_mul_inner (u i) (u j)).symm
    convert h using 1
    apply Finset.sum_congr rfl; intro k _
    rw [real_inner_comm (u i) (B k)]
  have he : (chartMetric F x).det=(K.det)^2 := by rw [hG,Matrix.det_mul,Matrix.det_transpose]; ring
  rw [he]
  have hn := chartMetric_det_nonzero F x hI
  rw [he] at hn
  exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm hn)
#print axioms chartMetric_det_positive
end
end ChernFive
