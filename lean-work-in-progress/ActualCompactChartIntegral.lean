import ActualDensityContinuity
import ActualAtlasVolume
import Mathlib.MeasureTheory.Integral.IntegrableOn
open Set Function Filter MeasureTheory
open scoped BigOperators Topology ContDiff ENNReal Manifold
namespace ChernFive
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 200000
variable {M H : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace Coord5 M] [T2Space M]
    [IsManifold 𝓘(ℝ,Coord5) ∞ M] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
theorem actual_compact_chart_integrable (F : M→H) (hF:ContMDiff 𝓘(ℝ,Coord5) 𝓘(ℝ,H) ∞ F) (a:M)
    (f : M→ℝ) (hf:Continuous f) (hc:HasCompactSupport f) (hs:tsupport f⊆(chartAt Coord5 a).source) :
    Integrable f (actualChartMeasure F a) := by
  classical
  let e:=chartAt Coord5 a
  let d:=fun y=>volumeDensity (chartMetric (chartImmersion F a) y)
  let v:=fun y=>d y*f ((actualMeasuredChart a).invMap y)
  let K:=e '' (tsupport f)
  have hK:IsCompact K:=hc.image_of_continuousOn (e.continuousOn.mono hs)
  have hKT:K⊆e.target:=by rintro _ ⟨z,hz,rfl⟩;exact e.map_source (hs hz)
  have hd:ContinuousOn d e.target := density_continuousOn F hF a
  have hv : ContinuousOn v K := by
    apply (hd.mono hKT).mul
    have hfc : ContinuousOn (f∘e.symm) K := hf.continuousOn.comp (e.continuousOn_symm.mono hKT) (mapsTo_univ _ _)
    apply hfc.congr
    intro y hy
    simp only [Function.comp_apply]
    rw [actualMeasuredChart_inv a (hKT hy)]
  have hvI : IntegrableOn v K := hv.integrableOn_compact hK
  have hzero : ∀ y∈e.target,y∉K→v y=0 := by
    intro y hy hn
    have hns : e.symm y∉tsupport f := by
      intro h;apply hn;exact ⟨e.symm y,h,e.right_inv hy⟩
    have hn0 : e.symm y∉Function.support f := fun he=>hns (subset_tsupport f he)
    have hf0 : f (e.symm y)=0 := by simpa [Function.support] using hn0
    unfold v
    rw [actualMeasuredChart_inv a hy]
    change d y * f (e.symm y)=0
    rw [hf0,mul_zero]
  have hInd : Integrable (e.target.indicator v) := by
    have hOn : IntegrableOn (e.target.indicator v) K := hvI.congr_fun (fun y hy=>by simp [hKT hy]) hK.isClosed.measurableSet
    apply hOn.integrable_of_forall_not_mem_eq_zero
    intro y hn
    by_cases ht:y∈e.target
    · simp [ht,hzero y ht hn]
    · simp [ht]
  have hvT : IntegrableOn v e.target := (integrable_indicator_iff e.open_target.measurableSet).mp hInd
  have hdm : AEMeasurable (fun y=>ENNReal.ofReal (d y)) (volume.restrict e.target) :=
    (hd.aemeasurable e.open_target.measurableSet).ennreal_ofReal
  unfold actualChartMeasure inducedDensityMeasure
  rw [integrable_map_measure hf.measurable.aestronglyMeasurable (actualMeasuredChart a).inv_meas.aemeasurable]
  change Integrable (f ∘ (actualMeasuredChart a).invMap) ((volume.withDensity (fun y=>ENNReal.ofReal (d y))).restrict e.target)
  rw [restrict_withDensity e.open_target.measurableSet]
  rw [integrable_withDensity_iff_integrable_smul₀' hdm (Filter.Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
  simpa [Function.comp_def,ENNReal.toReal_ofReal,volumeDensity,Real.sqrt_nonneg,smul_eq_mul,v,d] using hvT
#print axioms actual_compact_chart_integrable
end
end ChernFive
