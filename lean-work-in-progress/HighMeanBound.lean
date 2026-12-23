import NearMean
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory
open scoped BigOperators
namespace ChernFive
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
theorem mean_square (w : Ω→ℝ) (hi : Integrable w μ)
    (h2 : Integrable (fun x=>(w x)^2) μ) : (∫ x,w x ∂μ)^2≤∫ x,(w x)^2 ∂μ := by
  let a := ∫ x,w x ∂μ
  have hp : ∀ x,2*a*w x-a^2≤(w x)^2 := fun x=>by nlinarith [sq_nonneg (w x-a)]
  have hI : Integrable (fun x=>2*a*w x-a^2) μ := (hi.const_mul (2*a)).sub (integrable_const _)
  have hh := integral_mono hI h2 hp
  rw [integral_sub (hi.const_mul (2*a)) (integrable_const _),integral_const_mul,mean_const μ] at hh
  change 2*a*a-a^2≤_ at hh
  nlinarith
theorem mean_W_strict (w : Ω→ℝ) (hw : ∀ x,0≤w x) (hi : Integrable w μ)
    (h2 : Integrable (fun x=>(w x)^2) μ) (hW : (∫ x,(w x)^2 ∂μ)≤1385) :
    (∫ x,w x ∂μ)<38 := by
  have h := (mean_square μ w hi h2).trans hW
  have hn := integral_nonneg (μ:=μ) (f:=w) hw
  nlinarith
def highBound (m h : ℕ) : ℝ := (5:ℝ)^m*(if h=0 then 1 else if h=1 then 38 else 1385)
theorem high_monomial_mean (z Vn Wn : Ω→ℝ) (m h : ℕ)
    (hh : h≤2) (hV : ∀ x,0≤Vn x ∧ Vn x≤5) (hW : ∀ x,0≤Wn x)
    (hgraph : ∀ x,|z x|≤(Vn x)^m*(Wn x)^h)
    (hzI : Integrable z μ) (hWI : Integrable Wn μ)
    (hWI2 : Integrable (fun x=>(Wn x)^2) μ) (hW2 : (∫ x,(Wn x)^2 ∂μ)≤1385) :
    |∫ x,z x ∂μ|≤highBound m h := by
  have hzabs := hzI.abs
  have hpt : ∀ x,|z x|≤(5:ℝ)^m*(Wn x)^h := fun x=>
    (hgraph x).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hV x).1 (hV x).2 m) (pow_nonneg (hW x) _))
  apply (abs_integral_le_integral_abs (μ:=μ) (f:=z)).trans
  interval_cases h
  · have hh := integral_mono hzabs (integrable_const ((5:ℝ)^m)) (fun x=>by simpa using hpt x)
    rw [mean_const μ] at hh
    simpa [highBound] using hh
  · have hh := integral_mono hzabs (hWI.const_mul ((5:ℝ)^m)) (fun x=>by simpa using hpt x)
    rw [integral_const_mul] at hh
    have h38 := (mean_W_strict μ Wn hW hWI hWI2 hW2).le
    exact hh.trans (by simpa [highBound] using mul_le_mul_of_nonneg_left h38 (by positivity : 0≤(5:ℝ)^m))
  · have hh := integral_mono hzabs (hWI2.const_mul ((5:ℝ)^m)) hpt
    rw [integral_const_mul] at hh
    exact hh.trans (by simpa [highBound] using mul_le_mul_of_nonneg_left hW2 (by positivity : 0≤(5:ℝ)^m))
#print axioms mean_square
#print axioms high_monomial_mean
end
end ChernFive
