import NearMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open MeasureTheory
namespace ChernFive
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
lemma mean_cube (e : Ω→ℝ) (he : ∀ x,0≤e x) (hI : Integrable e μ)
    (h3 : Integrable (fun x=>(e x)^3) μ) : (∫ x,e x ∂μ)^3≤∫ x,(e x)^3 ∂μ := by
  let a:=∫ x,e x ∂μ
  have ha : 0≤a := integral_nonneg he
  have hpt : ∀ x,3*a^2*e x-2*a^3≤(e x)^3 := by
    intro x
    have hh := mul_nonneg (sq_nonneg (e x-a)) (show 0≤e x+2*a from by linarith [he x])
    nlinarith
  have hlin : Integrable (fun x=>3*a^2*e x-2*a^3) μ := (hI.const_mul (3*a^2)).sub (integrable_const _)
  have h := integral_mono hlin h3 hpt
  rw [integral_sub (hI.const_mul _) (integrable_const _),integral_const_mul,mean_const μ] at h
  change 3*a^2*a-2*a^3≤_ at h
  nlinarith
/-- The exact near-endpoint scalar contradiction. The geometric identities
are explicit numerical premises, not asserted here for an immersion. -/
theorem near_from_means (b N L F E : ℝ) (hN : N=1-5*b) (hpos : 0<N)
    (hb : 99/500≤b) (hE : 0≤E)
    (hV : 0≤(1-23/2*b)*N+3/2*L) (hF : F≤2*N)
    (hP : 3*L≤(1+4*b+4*E)*N) (hEf : 8*E^3≤F) : False := by
  have hi : (23*b-2)*N≤3*L := by nlinarith
  have hineq := le_trans hi hP
  have hd : 23*b-2≤1+4*b+4*E := le_of_mul_le_mul_right hineq hpos
  have hElo : (19:ℝ)/100≤E := by linarith
  have hNhi : N≤1/100 := by linarith
  have hc : ((19:ℝ)/100)^3≤E^3 := pow_le_pow_left₀ (by norm_num) hElo _
  nlinarith
/-- Given the pointwise defect-cube bound and the manuscript's explicit
integral estimates, the forbidden interval is excluded. -/
theorem near_measure_contradiction (b N L F : ℝ) (e f : Ω→ℝ)
    (he : ∀ x,0≤e x) (heI : Integrable e μ) (he3I : Integrable (fun x=>(e x)^3) μ)
    (hfI : Integrable f μ) (hf : ∀ x,8*(e x)^3≤f x) (hFm : F=∫ x,f x ∂μ)
    (hN : N=1-5*b) (hpos : 0<N) (hb : 99/500≤b)
    (hV : 0≤(1-23/2*b)*N+3/2*L) (hF : F≤2*N)
    (hP : 3*L≤(1+4*b+4*(∫ x,e x ∂μ))*N) : False := by
  have h := integral_mono (he3I.const_mul 8) hfI hf
  rw [integral_const_mul,←hFm] at h
  have hE := mul_le_mul_of_nonneg_left (mean_cube μ e he heI he3I) (by norm_num : (0:ℝ)≤8)
  exact near_from_means b N L F _ hN hpos hb (integral_nonneg he) hV hF hP (hE.trans h)
#print axioms mean_cube
#print axioms near_from_means
#print axioms near_measure_contradiction
end
end ChernFive
