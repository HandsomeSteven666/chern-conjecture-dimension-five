import ImmersionMetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Basic
open Filter
open scoped BigOperators RealInnerProductSpace Topology ContDiff
namespace ChernFive
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
theorem ambient_sphere_tangent (F : Coord5→H) (x : Coord5)
    (hF : DifferentiableAt ℝ F x) (hS : (fun y=>⟪F y,F y⟫)=ᶠ[𝓝 x] fun _=>1) (i:Ix) :
    ⟪F x,ambientD F x i⟫=0 := by
  have h:=congrArg (fun D:Coord5→L[ℝ]ℝ=>D (chartBasis i)) hS.fderiv_eq
  dsimp only at h
  rw [fderiv_inner_apply ℝ hF hF,fderiv_const] at h
  change ⟪F x,ambientD F x i⟫+⟪ambientD F x i,F x⟫=0 at h
  have hh := real_inner_comm (ambientD F x i) (F x)
  linarith
theorem ambientD_smooth (F : Coord5→H) (x : Coord5) (hF : ContDiffAt ℝ ∞ F x) (i : Ix) :
    ContDiffAt ℝ ∞ (fun y=>ambientD F y i) x := by
  unfold ambientD
  exact (hF.fderiv_right (by simp : (∞ : WithTop ℕ∞)+1≤∞)).clm_apply contDiffAt_const
theorem ambient_sphere_second (F : Coord5→H) (x : Coord5)
    (hF : ∀ᶠ y in 𝓝 x,ContDiffAt ℝ ∞ F y) (hS : (fun y=>⟪F y,F y⟫)=ᶠ[𝓝 x] fun _=>1) (i j:Ix) :
    ⟪F x,ambientD2 F x i j⟫= -chartMetric F x i j := by
  have ht : (fun y=>⟪F y,ambientD F y i⟫)=ᶠ[𝓝 x] fun _=>0 := by
    filter_upwards [hF,eventually_eventually_nhds.mpr hS] with y hFy hSy
    exact ambient_sphere_tangent F y (hFy.differentiableAt (by simp)) hSy i
  have hd := congrArg (fun D:Coord5→L[ℝ]ℝ=>D (chartBasis j)) ht.fderiv_eq
  have hF' := hF.self_of_nhds.differentiableAt (by simp)
  have hDi := (ambientD_smooth F x hF.self_of_nhds i).differentiableAt (by simp)
  dsimp only at hd
  rw [fderiv_inner_apply ℝ hF' hDi,fderiv_const] at hd
  change ⟪F x,ambientD2 F x i j⟫+⟪ambientD F x j,ambientD F x i⟫=0 at hd
  have hh := real_inner_comm (ambientD F x j) (ambientD F x i)
  change _= -⟪ambientD F x i,ambientD F x j⟫
  linarith
#print axioms ambient_sphere_second
end
end ChernFive
