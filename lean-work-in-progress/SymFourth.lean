import Moments
open scoped BigOperators
namespace ChernFive
noncomputable section
abbrev Fourth := Ix→Ix→Ix→Ix→ℝ
def normFourth (U : Fourth) : ℝ := ∑ i,∑ j,∑ k,∑ t,(U i j k t)^2
def dotFourth (U V : Fourth) : ℝ := ∑ i,∑ j,∑ k,∑ t,U i j k t*V i j k t
def symFourth (U : Fourth) : Fourth := fun i j k t =>
  (U i j k t+U i j t k+U i k t j+U j k t i)/4
def corrFourth (l : Ix→ℝ) (b : ℝ) : Fourth := fun i j k t =>
  (comm l b i j k t+comm l b i k j t+comm l b j k i t)/4
theorem fourth_split (U : Fourth) (l : Ix→ℝ) (b : ℝ)
    (h12 : ∀ i j k t,U i j k t=U j i k t)
    (h23 : ∀ i j k t,U i j k t=U i k j t)
    (hc : ∀ i j k t,U i j k t-U i j t k=comm l b i j k t) :
    ∀ i j k t,U i j k t-symFourth U i j k t=corrFourth l b i j k t := by
  intro i j k t
  unfold symFourth corrFourth
  rw [←hc,←hc,←hc]
  have h1 := h23 i j k t
  have h2 := h12 i j k t
  have h3 := h23 j i k t
  linarith
#print axioms fourth_split
end
end ChernFive
