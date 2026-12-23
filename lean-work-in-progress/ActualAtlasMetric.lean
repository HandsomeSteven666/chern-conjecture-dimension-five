import ActualMeasuredChart
import ImmersionMetricChange
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
open Set Filter MeasureTheory
open scoped BigOperators ContDiff Manifold Topology
namespace ChernFive
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 300000
variable {M H : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace Coord5 M]
  [IsManifold 𝓘(ℝ,Coord5) ∞ M] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H]
def chartImmersion (F : M→H) (a : M) : Coord5→H := F∘(chartAt Coord5 a).symm
def chartTransition (a b : M) : Coord5→Coord5 := (chartAt Coord5 b)∘(chartAt Coord5 a).symm
def chartOverlap (a b : M) : Set Coord5 := (chartAt Coord5 a) '' ((chartAt Coord5 a).source∩(chartAt Coord5 b).source)
theorem chartOverlap_open (a b : M) : IsOpen (chartOverlap a b) :=
  (chartAt Coord5 a).isOpen_image_of_subset_source ((chartAt Coord5 a).open_source.inter (chartAt Coord5 b).open_source) inter_subset_left
theorem chartImmersion_smooth (F : M→H) (hF:ContMDiff 𝓘(ℝ,Coord5) 𝓘(ℝ,H) ∞ F) (a : M)
    {y:Coord5} (hy : y∈(chartAt Coord5 a).target) : ContDiffAt ℝ ∞ (chartImmersion F a) y := by
  have ha : ContMDiffAt 𝓘(ℝ,Coord5) 𝓘(ℝ,Coord5) ∞ (chartAt Coord5 a).symm y :=
    (contMDiffOn_chart_symm (I:=𝓘(ℝ,Coord5)) (x:=a) (n:=∞)).contMDiffAt ((chartAt Coord5 a).open_target.mem_nhds hy)
  exact (hF.contMDiffAt.comp y ha).contDiffAt
theorem chartTransition_smooth (a b : M) {y:Coord5} (hy : y∈chartOverlap a b) :
    ContDiffAt ℝ ∞ (chartTransition a b) y := by
  obtain ⟨z,⟨hza,hzb⟩,rfl⟩:=hy
  let e:=chartAt Coord5 a
  let f:=chartAt Coord5 b
  have he : ContMDiffAt 𝓘(ℝ,Coord5) 𝓘(ℝ,Coord5) ∞ e.symm (e z) :=
    (contMDiffOn_chart_symm (I:=𝓘(ℝ,Coord5)) (x:=a) (n:=∞)).contMDiffAt (e.open_target.mem_nhds (e.map_source hza))
  have hf : ContMDiffAt 𝓘(ℝ,Coord5) 𝓘(ℝ,Coord5) ∞ f (e.symm (e z)) := by
    rw [e.left_inv hza]
    exact (contMDiffOn_chart (I:=𝓘(ℝ,Coord5)) (x:=b) (n:=∞)).contMDiffAt (f.open_source.mem_nhds hzb)
  exact (hf.comp (e z) he).contDiffAt
theorem atlasMetric_pullback (F : M→H) (hF:ContMDiff 𝓘(ℝ,Coord5) 𝓘(ℝ,H) ∞ F) (a b:M)
    {y:Coord5} (hy:y∈chartOverlap a b) :
    chartMetric (chartImmersion F a) y=metricPullback (chartMetric (chartImmersion F b) (chartTransition a b y)) (jacMatrix (chartTransition a b) y) := by
  have hEq : chartImmersion F a =ᶠ[𝓝 y] chartImmersion F b∘chartTransition a b := by
    filter_upwards [(chartOverlap_open a b).mem_nhds hy] with w hw
    obtain ⟨z,⟨hza,hzb⟩,rfl⟩:=hw
    simp [chartImmersion,chartTransition,Function.comp_def,(chartAt Coord5 a).left_inv hza,(chartAt Coord5 b).left_inv hzb]
  have hφ := (chartTransition_smooth a b hy).differentiableAt (by simp)
  have hyb : chartTransition a b y∈(chartAt Coord5 b).target := by
    obtain ⟨z,⟨hza,hzb⟩,rfl⟩:=hy
    simp [chartTransition,Function.comp_def,(chartAt Coord5 a).left_inv hza,(chartAt Coord5 b).map_source hzb]
  have hFb := (chartImmersion_smooth F hF b hyb).differentiableAt (by simp)
  have hg : chartMetric (chartImmersion F a) y=chartMetric (chartImmersion F b∘chartTransition a b) y := by
    unfold chartMetric ambientD
    rw [hEq.fderiv_eq]
  rw [hg,chartMetric_change _ _ _ hFb hφ]
#print axioms chartImmersion_smooth
#print axioms atlasMetric_pullback
end
end ChernFive
