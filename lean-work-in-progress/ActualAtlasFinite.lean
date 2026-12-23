import ActualCompactPartition
import ActualCompactChartIntegral
open Set Function Filter MeasureTheory
open scoped BigOperators Topology ContDiff ENNReal Manifold
namespace ChernFive
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 200000
variable {M H : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace Coord5 M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,Coord5) ∞ M] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
theorem actualAtlas_integrable (F : M→H) (hF:ContMDiff 𝓘(ℝ,Coord5) 𝓘(ℝ,H) ∞ F)
    (ρ : SmoothPartitionOfUnity M 𝓘(ℝ,Coord5) M univ) (J : Finset M)
    (hρ : ρ.IsSubordinate (fun i=>(chartAt Coord5 i).source)) (f:M→ℝ) (hf:Continuous f) :
    Integrable f (actualAtlasMeasure F ρ J) := by
  classical
  unfold actualAtlasMeasure
  apply (gluedAtlasMeasure_integral (fun i:J=>actualChartMeasure F i.val) (fun i x=>ρ i.val x) f
    (fun i=>(ρ i.val).contMDiff.continuous.measurable) (fun i x=>ρ.nonneg i.val x) _).1
  intro i
  exact actual_compact_chart_integrable F hF i.val _ ((ρ i.val).contMDiff.continuous.mul hf)
    (HasCompactSupport.of_compactSpace _) (tsupport_mul_subset_left.trans (hρ i.val))
theorem actualAtlas_finite (F : M→H) (hF:ContMDiff 𝓘(ℝ,Coord5) 𝓘(ℝ,H) ∞ F)
    (ρ : SmoothPartitionOfUnity M 𝓘(ℝ,Coord5) M univ) (J : Finset M)
    (hρ : ρ.IsSubordinate (fun i=>(chartAt Coord5 i).source)) : IsFiniteMeasure (actualAtlasMeasure F ρ J) :=
  (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ)≠0)).mp (actualAtlas_integrable F hF ρ J hρ (fun _=>1) continuous_const)
theorem actualChart_source_pos (F : M→H) (hF:ContMDiff 𝓘(ℝ,Coord5) 𝓘(ℝ,H) ∞ F)
    (hImm:∀ a y,y∈(chartAt Coord5 a).target→Function.Injective (fderiv ℝ (chartImmersion F a) y))
    (a:M) : actualChartMeasure F a (chartAt Coord5 a).source≠0 := by
  classical
  let e:=chartAt Coord5 a
  let d:=fun y=>volumeDensity (chartMetric (chartImmersion F a) y)
  unfold actualChartMeasure
  rw [inducedDensityMeasure_apply _ _ _ _ e.open_source.measurableSet]
  change (∫⁻ y in e '' (e.source∩e.source),ENNReal.ofReal (d y))≠0
  rw [inter_self,e.image_source_eq_target]
  have hd:ContinuousOn d e.target := density_continuousOn F hF a
  have hdm:AEMeasurable (fun y=>ENNReal.ofReal (d y)) (volume.restrict e.target) :=
    (hd.aemeasurable e.open_target.measurableSet).ennreal_ofReal
  intro hz
  have hzero := (lintegral_eq_zero_iff' hdm).mp hz
  have hpos : ∀ y∈e.target,ENNReal.ofReal (d y)≠0 := by
    intro y hy
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (chartMetric_det_positive _ _ (hImm a y hy))))
  have hfalse : ∀ᵐ y ∂volume.restrict e.target, False := by
    filter_upwards [hzero,ae_restrict_mem e.open_target.measurableSet] with y hy ht
    exact hpos y ht hy
  have hm : volume e.target=0 := by simpa [ae_iff,Measure.restrict_apply MeasurableSet.univ] using hfalse
  exact (ne_of_gt (e.open_target.measure_pos volume ⟨e a,e.map_source (mem_chart_source _ _)⟩)) hm
theorem actualAtlas_positive [Nonempty M] (F : M→H) (hF:ContMDiff 𝓘(ℝ,Coord5) 𝓘(ℝ,H) ∞ F)
    (hImm:∀ a y,y∈(chartAt Coord5 a).target→Function.Injective (fderiv ℝ (chartImmersion F a) y))
    (ρ : SmoothPartitionOfUnity M 𝓘(ℝ,Coord5) M univ) (J : Finset M)
    (hρ : ρ.IsSubordinate (fun i=>(chartAt Coord5 i).source)) (hsum : ∀ x,∑ i∈J,ρ i x=1) :
    actualAtlasMeasure F ρ J univ≠0 := by
  classical
  obtain ⟨x⟩ := ‹Nonempty M›
  have hJ:J.Nonempty:=by by_contra h;rw [Finset.not_nonempty_iff_eq_empty.mp h] at hsum;simpa using hsum x
  obtain ⟨a,ha⟩:=hJ
  have hEq:=actualAtlasMeasure_restrict F hF hImm ρ J hρ hsum ⟨a,ha⟩
  intro hz
  have hU : actualAtlasMeasure F ρ J (chartAt Coord5 a).source=0:=measure_mono_null (subset_univ _) hz
  have h := congrArg (fun μ:Measure M=>μ univ) hEq
  change (actualAtlasMeasure F ρ J).restrict (chartAt Coord5 a).source univ=(actualChartMeasure F a).restrict (chartAt Coord5 a).source univ at h
  rw [Measure.restrict_apply_univ,Measure.restrict_apply_univ] at h
  exact actualChart_source_pos F hF hImm a (h.symm.trans hU)
#print axioms actualAtlas_finite
#print axioms actualAtlas_positive
end
end ChernFive
