import ChartDensityTransform
import Mathlib.MeasureTheory.Measure.WithDensity

open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
namespace ChernFive
noncomputable section

-- Adapted from the independently verified chart-measure gluing in the
-- five-dimensional Chern workspace (AtlasVolume/AtlasOverlap/AtlasIntegralGlue).
-- We use measurable chart targets rather than open targets, so this applies
-- equally to interior charts and true manifold-with-boundary charts.
structure MeasuredChart (M E:Type*) [MeasurableSpace M] [MeasurableSpace E] where
  source:Set M
  target:Set E
  toMap:M→E
  invMap:E→M
  source_meas:MeasurableSet source
  target_meas:MeasurableSet target
  inv_meas:Measurable invMap
  map_source:MapsTo toMap source target
  map_target:MapsTo invMap target source
  left_inv:LeftInvOn invMap toMap source
  right_inv:RightInvOn invMap toMap target

variable {M E:Type*} [MeasurableSpace M] [MeasurableSpace E]

theorem MeasuredChart.image_eq_target_inter_preimage (e:MeasuredChart M E) {s:Set M}
    (hs:s⊆e.source):e.toMap '' s=e.target∩e.invMap ⁻¹' s:=by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨e.map_source (hs hx),by simpa [e.left_inv (hs hx)] using hx⟩
  · rintro ⟨hy,hy'⟩
    exact ⟨e.invMap y,hy',e.right_inv hy⟩

def inducedDensityMeasure (e:MeasuredChart M E) (μ:Measure E) (v:E→ℝ):Measure M:=
    Measure.map e.invMap ((μ.withDensity (fun y=>ENNReal.ofReal (v y))).restrict e.target)

theorem inducedDensityMeasure_apply (e:MeasuredChart M E) (μ:Measure E) (v:E→ℝ)
    (s:Set M) (hs:MeasurableSet s):
    inducedDensityMeasure e μ v s=
      ∫⁻ y in e.toMap '' (s∩e.source),ENNReal.ofReal (v y) ∂μ:=by
  unfold inducedDensityMeasure
  rw [Measure.map_apply e.inv_meas hs,Measure.restrict_apply (e.inv_meas hs),
    withDensity_apply _ ((e.inv_meas hs).inter e.target_meas)]
  have hset:e.invMap ⁻¹' s∩e.target=e.toMap '' (s∩e.source):=by
    ext y
    constructor
    · rintro ⟨hy,hyt⟩
      exact ⟨e.invMap y,⟨hy,e.map_target hyt⟩,e.right_inv hyt⟩
    · rintro ⟨x,⟨hx,hxs⟩,rfl⟩
      exact ⟨by simpa [e.left_inv hxs] using hx,e.map_source hxs⟩
  rw [hset]

theorem inducedDensity_integral (e:MeasuredChart M E) (μ:Measure E) (v:E→ℝ)
    (G:M→ℝ) (hG:Measurable G) (hv:∀ y,0≤v y)
    (hvm:AEMeasurable (fun y=>ENNReal.ofReal (v y)) (μ.restrict e.target)):
    (∫ z,G z ∂inducedDensityMeasure e μ v)=
      ∫ y in e.target,v y*G (e.invMap y) ∂μ:=by
  unfold inducedDensityMeasure
  rw [integral_map e.inv_meas.aemeasurable hG.aestronglyMeasurable,
     setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hvm
      (Filter.Eventually.of_forall fun _=>ENNReal.ofReal_lt_top) _ e.target_meas]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem e.target_meas] with y hy
  simp [ENNReal.toReal_ofReal,hv y,smul_eq_mul]

def measuredChartOverlap (e f:MeasuredChart M E):Set E:=
  e.toMap '' (e.source∩f.source)
def measuredChartTransition (e f:MeasuredChart M E):E→E:=f.toMap∘e.invMap

theorem measuredChartTransition_inj (e f:MeasuredChart M E):
    InjOn (measuredChartTransition e f) (measuredChartOverlap e f):=by
  rintro _ ⟨x,⟨hx,hxf⟩,rfl⟩ _ ⟨y,⟨hy,hyf⟩,rfl⟩ h
  simp only [measuredChartTransition,Function.comp_apply,e.left_inv hx,e.left_inv hy] at h
  have hh:=congrArg f.invMap h
  rw [f.left_inv hxf,f.left_inv hyf] at hh
  exact congrArg e.toMap hh

-- Real Jacobian overlap identity for a metric atlas, with differentiability
-- within its actual measurable chart overlap (including half-space domains).
theorem metric_chart_overlap_measure_eq (e f:MeasuredChart M Coord5) (g_e g_f:MetricField)
    (L:Coord5→Coord5→L[ℝ]Coord5)
    (hDiff:∀ x∈measuredChartOverlap e f,HasFDerivWithinAt (measuredChartTransition e f) (L x)
       (measuredChartOverlap e f) x)
    (hPull:∀ x∈measuredChartOverlap e f,
       g_e x=metricPullback (g_f (measuredChartTransition e f x)) (jacobianMatrix (L x)))
    (hDet:∀ x∈measuredChartOverlap e f,0≤Matrix.det (g_f (measuredChartTransition e f x))):
    (inducedDensityMeasure e volume (fun x=>volumeDensity (g_e x))).restrict (e.source∩f.source)=
    (inducedDensityMeasure f volume (fun x=>volumeDensity (g_f x))).restrict (e.source∩f.source):=by
  apply Measure.ext
  intro s hs
  rw [Measure.restrict_apply hs,Measure.restrict_apply hs]
  let q:=s∩(e.source∩f.source)
  have hq:MeasurableSet q:=hs.inter (e.source_meas.inter f.source_meas)
  have hqe:q⊆e.source:=fun _ h=>h.2.1
  have hqf:q⊆f.source:=fun _ h=>h.2.2
  have hqe':q∩e.source=q:=inter_eq_left.mpr hqe
  have hqf':q∩f.source=q:=inter_eq_left.mpr hqf
  change inducedDensityMeasure e volume (fun x=>volumeDensity (g_e x)) q=
    inducedDensityMeasure f volume (fun x=>volumeDensity (g_f x)) q
  rw [inducedDensityMeasure_apply _ _ _ _ hq,inducedDensityMeasure_apply _ _ _ _ hq,hqe',hqf']
  have hsub:e.toMap '' q⊆measuredChartOverlap e f:=image_mono (fun _ h=>h.2)
  have hmeas:MeasurableSet (e.toMap '' q):=by
    rw [e.image_eq_target_inter_preimage hqe]
    exact e.target_meas.inter (e.inv_meas hq)
  have himg:measuredChartTransition e f '' (e.toMap '' q)=f.toMap '' q:=by
    rw [image_image]
    apply image_congr
    intro x hx
    simp [measuredChartTransition,e.left_inv (hqe hx)]
  rw [←himg,lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hmeas
    (fun x hx=>(hDiff x (hsub hx)).mono hsub) ((measuredChartTransition_inj e f).mono hsub)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hmeas] with x hx
  have hh:=density_coordinate_transform (g_f (measuredChartTransition e f x)) (jacobianMatrix (L x)) (hDet x (hsub hx))
  rw [hPull x (hsub hx),hh,jacobianMatrix_det,ENNReal.ofReal_mul (abs_nonneg _)]

#print axioms inducedDensityMeasure_apply
#print axioms inducedDensity_integral
#print axioms metric_chart_overlap_measure_eq
end
end ChernFive
