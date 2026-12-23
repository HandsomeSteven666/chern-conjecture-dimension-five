import ActualAtlasMetric
import GlobalAtlasMeasure
open Set Filter MeasureTheory
open scoped Topology BigOperators ContDiff ENNReal Manifold
namespace ChernFive
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 200000
variable {M H : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace Coord5 M]
  [IsManifold 𝓘(ℝ,Coord5) ∞ M] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H]
def actualChartMeasure (F : M→H) (a : M) : Measure M :=
    inducedDensityMeasure (actualMeasuredChart a) volume (fun y=>volumeDensity (chartMetric (chartImmersion F a) y))
theorem actualMeasuredChart_inv (a : M) {y : Coord5} (hy:y∈(chartAt Coord5 a).target) :
    (actualMeasuredChart a).invMap y=(chartAt Coord5 a).symm y := by
  classical
  change (chartAt Coord5 a).target.piecewise (chartAt Coord5 a).symm (fun _=>a) y=_
  exact piecewise_eq_of_mem _ _ _ hy
theorem actualChartTransition_eq (a b:M) {y:Coord5} (hy:y∈chartOverlap a b) :
    measuredChartTransition (actualMeasuredChart a) (actualMeasuredChart b) y=chartTransition a b y := by
  have ht : y∈(chartAt Coord5 a).target := by
    obtain ⟨z,⟨hza,_⟩,rfl⟩:=hy;exact (chartAt Coord5 a).map_source hza
  change (chartAt Coord5 b) ((actualMeasuredChart a).invMap y)=_
  rw [actualMeasuredChart_inv a ht]
  rfl
theorem actualChartOverlap_measure (F : M→H) (hF:ContMDiff 𝓘(ℝ,Coord5) 𝓘(ℝ,H) ∞ F)
    (hImm:∀ a y,y∈(chartAt Coord5 a).target→Function.Injective (fderiv ℝ (chartImmersion F a) y))
    (a b : M) :
    (actualChartMeasure F a).restrict ((chartAt Coord5 a).source∩(chartAt Coord5 b).source)=
      (actualChartMeasure F b).restrict ((chartAt Coord5 a).source∩(chartAt Coord5 b).source) := by
  unfold actualChartMeasure
  apply metric_chart_overlap_measure_eq (actualMeasuredChart a) (actualMeasuredChart b)
    (chartMetric (chartImmersion F a)) (chartMetric (chartImmersion F b)) (fderiv ℝ (chartTransition a b))
  · intro y hy
    change y∈chartOverlap a b at hy
    have h := (chartTransition_smooth a b hy).differentiableAt (by simp)
    apply h.hasFDerivAt.hasFDerivWithinAt.congr
    · intro z hz;exact actualChartTransition_eq a b hz
    · exact actualChartTransition_eq a b hy
  · intro y hy
    change y∈chartOverlap a b at hy
    rw [actualChartTransition_eq a b hy]
    exact atlasMetric_pullback F hF a b hy
  · intro y hy
    change y∈chartOverlap a b at hy
    rw [actualChartTransition_eq a b hy]
    have hby : chartTransition a b y∈(chartAt Coord5 b).target := by
      obtain ⟨z,⟨hza,hzb⟩,rfl⟩:=hy
      simp [chartTransition,Function.comp_def,(chartAt Coord5 a).left_inv hza,(chartAt Coord5 b).map_source hzb]
    exact (chartMetric_det_positive _ _ (hImm b _ hby)).le
#print axioms actualChartOverlap_measure
end
end ChernFive
