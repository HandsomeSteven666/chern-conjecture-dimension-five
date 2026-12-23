import ActualNetworkVertex
import ActualLapTDerivativeBound
open scoped BigOperators Matrix Topology ContDiff RealInnerProductSpace
open Filter
namespace ChernFive
noncomputable section
set_option maxHeartbeats 45000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [CompleteSpace H]
theorem normalizedSymJet_sq_le (c : ℝ) (F ν : Coord5→H) (r : ℕ) (x : Coord5)
    (hgi : ∀ a b,invChartMetric F x a b=kd a b) :
    tensorNormSq (normalizedSymJet c F ν r x)≤(c^(r+1))^2*shapeJetNorm F ν r x := by
  have he : tensorNormSq (normalizedSymJet c F ν r x)=(c^(r+1))^2*tensorNormSq (symAvg slotAction (shapeJet F ν r x)) := by
    unfold tensorNormSq normalizedSymJet
    simp_rw [mul_pow]
    rw [Finset.mul_sum]
  rw [he,shapeJetNorm_normal F ν x r hgi]
  exact mul_le_mul_of_nonneg_left (symAvg_normSq slotAction _) (sq_nonneg _)
theorem normalizedSymJet_W_sq (c : ℝ) (F ν : Coord5→H) (x : Coord5)
    (hgi : ∀ a b,invChartMetric F x a b=kd a b) :
    tensorNormSq (normalizedSymJet c F ν 3 x)=c^8*shapeWNorm F ν x := by
  rw [shapeWNorm_normal F ν x hgi]
  unfold tensorNormSq normalizedSymJet shapeW
  simp_rw [mul_pow]
  rw [Finset.mul_sum]
  ring
theorem actual_normalized_TV_norms (F ν : Coord5→H) (x : Coord5) (hdim : Module.finrank ℝ H=7)
    (hF : ∀ᶠ y in 𝓝 x,ContDiffAt ℝ ∞ F y) (hI : ∀ᶠ y in 𝓝 x,Function.Injective (fderiv ℝ F y))
    (hS : ∀ᶠ y in 𝓝 x,⟪F y,F y⟫=1) (hν : smoothLocalNormal F ν x)
    (hmin : localMeanCurvatureScalar F ν=ᶠ[𝓝 x] fun _=>0) (S : ℝ) (hconst : shapeJetNorm F ν 0=ᶠ[𝓝 x] fun _=>S)
    (h0 : ∀ a b c,actualΓ F x a b c=0) (hgi : ∀ a b,invChartMetric F x a b=kd a b)
    (l : Ix→ℝ) (hl : ∀ a b,shape2 F ν x a b=shape l a b) (c : ℝ) (hc : c^2*S=1) (hb : 5*c^2≤1) :
    tensorNormSq (normalizedSymJet c F ν 1 x)≤1 ∧ tensorNormSq (normalizedSymJet c F ν 2 x)≤25 := by
  have ht : sqT (scaledT c (shape3 F ν x))=1-5*c^2 := by
    rw [scaled_T_norm,←shape3_norm F ν x hgi,Simons_norm_identity F ν x hdim hF hI hS hν hmin S hconst h0 hgi]
    calc
      _ = (c^2*S)^2-5*c^2*(c^2*S) := by ring
      _ = _ := by rw [hc];ring
  have hu := actual_U_norm_bound F ν x hdim hF hI hS hν hmin S hconst h0 hgi l hl c hc hb
  constructor
  · apply (normalizedSymJet_sq_le c F ν 1 x hgi).trans
    rw [shape3_norm F ν x hgi]
    have h := scaled_T_norm c (shape3 F ν x)
    rw [ht] at h
    rw [show (c^(1+1))^2=c^4 by ring,←h]
    nlinarith [sq_nonneg c]
  · apply (normalizedSymJet_sq_le c F ν 2 x hgi).trans
    rw [shape4_norm F ν x hgi]
    have h := scaled_U_norm c (shape4 F ν x)
    rw [show (c^(2+1))^2=c^6 by ring,←h]
    linarith only [h,hu]
#print axioms normalizedSymJet_sq_le
#print axioms normalizedSymJet_W_sq
#print axioms actual_normalized_TV_norms
end
end ChernFive
