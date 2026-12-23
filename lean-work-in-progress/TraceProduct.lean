import Moments
namespace ChernFive
noncomputable section
def traceProduct (l : Ix→ℝ) (p : List ℕ) : ℝ := (p.map (moment l)).prod
end
end ChernFive
