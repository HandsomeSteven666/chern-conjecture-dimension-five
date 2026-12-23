import HighRowResidualBound
import ActualGlobalWBound
import ActualNearGlobal
open scoped BigOperators Matrix Topology ContDiff RealInnerProductSpace Manifold ENNReal
open Filter Set MeasureTheory
namespace ChernFive
noncomputable section
set_option maxHeartbeats 60000
set_option maxRecDepth 3500
variable {M H : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace Coord5 M] [IsManifold 𝓘(ℝ,Coord5) ∞ M]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [CompleteSpace H]
def highRowGlobalValue (g : HighGraphRow) (h : highGraphCheck g=true) (hp : highRowSignEven g=true) (c : ℝ) (F : M→H) :
    M→ℝ := globalGeomValue (highRowScalarRule (H:=H) g h hp c) F
theorem actual_highRow_pointwise (g : HighGraphRow) (h : highGraphCheck g=true) (hp : highRowSignEven g=true)
    (F : M→H) (hdim : Module.finrank ℝ H=7)
    (hF : ContMDiff 𝓘(ℝ,Coord5) 𝓘(ℝ,H) ∞ F)
    (hImm : ∀ a y,y∈(chartAt Coord5 a).target→Function.Injective (fderiv ℝ (F∘(chartAt Coord5 a).symm) y))
    (hs : ∀ x,⟪F x,F x⟫=1) (hm : minimalSphereImmersion F)
    (S : ℝ) (hconst : ∀ x,globalShapeNorm F 0 x=S)
    (c : ℝ) (hc : c^2*S=1) (hb : 5*c^2≤1) (x : M) :
    0≤c^8*globalWNorm F x ∧
    |highRowGlobalValue g h hp c F x|≤
      (5:ℝ)^(g.kinds.count 4)*(Real.sqrt (c^8*globalWNorm F x))^(g.kinds.count 5) := by
  let e := chartAt Coord5 x
  let y := e x
  let K := F∘e.symm
  have hx : x∈e.source := mem_chart_source _ _
  have hy : y∈e.target := e.map_source hx
  have he : ∀ᶠ z in 𝓝 y,z∈e.target := e.open_target.mem_nhds hy
  have hK : ∀ᶠ z in 𝓝 y,ContDiffAt ℝ ∞ K z := he.mono fun z hz=>smooth_chart_contDiffAt_inf F hF x z hz
  have hKi : ∀ᶠ z in 𝓝 y,Function.Injective (fderiv ℝ K z) := he.mono fun z hz=>hImm x z hz
  have hKs : ∀ᶠ z in 𝓝 y,⟪K z,K z⟫=1 := Eventually.of_forall fun z=>hs _
  obtain ⟨ν,hν⟩ := chartLocalNormal_exists F hdim hF hImm hs x y hy
  have hKm : localMeanCurvatureScalar K ν=ᶠ[𝓝 y] fun _=>0 := by
    filter_upwards [he,eventually_eventually_nhds.mpr hν] with z hz hn
    exact hm x z hz ν hn
  have hKc : shapeJetNorm K ν 0=ᶠ[𝓝 y] fun _=>S :=
    (globalShapeNorm_local F hdim hF hImm hs x y hy ν hν 0).symm.trans (Eventually.of_forall fun _=>hconst _)
  obtain ⟨φ,l,hφ,hφ0,hφi,hG,hμ,hgi,h0,hl⟩ := actual_principal_chart K ν y hK hKi hν
  let G := K∘φ
  let μ := ν∘φ
  have hK' : ∀ᶠ z in 𝓝 (φ 0),ContDiffAt ℝ ∞ K z := by rw [hφ0];exact hK
  have hKi' : ∀ᶠ z in 𝓝 (φ 0),Function.Injective (fderiv ℝ K z) := by rw [hφ0];exact hKi
  have hν' : smoothLocalNormal K ν (φ 0) := by rw [hφ0];exact hν
  have hφe : ∀ᶠ z in 𝓝 (0:Coord5),ContDiffAt ℝ ∞ φ z := Eventually.of_forall fun _=>hφ.contDiffAt
  have hJ : ∀ᶠ z in 𝓝 (0:Coord5),(jacMatrix φ z).det≠0 := (smooth_reparam_immersion_near φ hφ hφi).mono fun z hz=>(jacMatrix_det_nonzero_iff φ z).2 hz
  have hGs := actual_V_reparam_sphere K φ y hKs hφ hφ0
  have hGm := actual_V_reparam_min K ν φ y hK hKi hν hKm hφ hφ0 hφi
  have hGc := actual_V_reparam_norm K ν φ y hK hKi hν S hKc hφ hφ0 hφi
  have hW : globalWNorm F x=shapeWNorm G μ 0 := by
    calc
      _=shapeWNorm K ν y := globalWNorm_chart F hdim hF hImm hs x x hx ν hν
      _=shapeWNorm K ν (φ 0) := congrArg (shapeWNorm K ν) hφ0.symm
      _=_ := (shapeWNorm_change K ν φ 0 hK' (hν'.mono fun _ h=>h.1) hKi'
        (hν'.mono fun _ h v=>(real_inner_comm _ _).trans (h.2.2.2 v)) hφe hJ).symm
  let R := highRowScalarRule (H:=H) g h hp c
  have hR : highRowGlobalValue g h hp c F x=R.value G μ 0 := by
    calc
      _=R.value K ν y := globalGeomValue_chart R F hdim hF hImm hs x x hx ν hν
      _=R.value K ν (φ 0) := congrArg (R.value K ν) hφ0.symm
      _=_ := (R.reparam K ν φ 0 hK' hKi' hν' hφe hJ).symm
  rw [hW,hR]
  constructor
  · rw [←normalizedSymJet_W_sq c G μ 0 hgi]
    unfold tensorNormSq
    exact Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  · exact highRow_actual_bound g h hp G μ 0 hdim (hG.mono fun _ h=>h.1)
       (hG.mono fun _ h=>h.2) hGs hμ hGm S hGc h0 hgi l hl c hc hb
theorem actual_highRow_mean (g : HighGraphRow) (h : highGraphCheck g=true) (hp : highRowSignEven g=true)
    (m : M) (ρ : SmoothPartitionOfUnity M 𝓘(ℝ,Coord5) M univ)
    (J : Finset M) (hρ : ρ.IsSubordinate (fun x=>(chartAt Coord5 x).source)) (hsum : ∀ x,∑ i∈J,ρ i x=1)
    (F : M→H) (hdim : Module.finrank ℝ H=7)
    (hF : ContMDiff 𝓘(ℝ,Coord5) 𝓘(ℝ,H) ∞ F)
    (hImm : ∀ a y,y∈(chartAt Coord5 a).target→Function.Injective (fderiv ℝ (F∘(chartAt Coord5 a).symm) y))
    (hs : ∀ x,⟪F x,F x⟫=1) (hm : minimalSphereImmersion F)
    (S : ℝ) (hconst : ∀ x,globalShapeNorm F 0 x=S)
    (c : ℝ) (hc : c^2*S=1) (hb : 5*c^2≤1) :
    |∫ x,highRowGlobalValue g h hp c F x ∂atlasMeanMeasure m ρ J F|≤
      highBound (g.kinds.count 4) (g.kinds.count 5) := by
  let μ := atlasMeanMeasure m ρ J F
  letI := atlasMeanMeasure_probability m ρ J hρ hsum F hF hImm
  let w := fun x=>Real.sqrt (c^8*globalWNorm F x)
  let z := highRowGlobalValue g h hp c F
  have hpt := actual_highRow_pointwise g h hp F hdim hF hImm hs hm S hconst c hc hb
  have hw : ∀ x,0≤w x := fun _=>Real.sqrt_nonneg _
  have hW2 : ∀ x,(w x)^2=c^8*globalWNorm F x := fun x=>Real.sq_sqrt (hpt x).1
  have hwc : Continuous w := Real.continuous_sqrt.comp (continuous_const.mul (globalWNorm_smooth F hdim hF hImm hs).continuous)
  have hzc : Continuous z :=
    (globalGeomValue_smooth (highRowScalarRule (H:=H) g h hp c) F hdim hF hImm hs).continuous
  have hI {f : M→ℝ} (hf : Continuous f) : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : (∫ x,(w x)^2 ∂μ)≤1385 := by
    simp_rw [hW2,integral_const_mul]
    exact actual_global_W_mean_bound m ρ J hρ hsum F hdim hF hImm hs hm S hconst c hc hb
  exact high_monomial_mean μ z (fun _=>5) w (g.kinds.count 4) (g.kinds.count 5)
    (highGraphCheck_sound g h).2.2.2.2.2 (fun _=>by norm_num) hw (fun x=>(hpt x).2)
    (hI hzc) (hI hwc) (hI (hwc.pow 2)) h2
#print axioms actual_highRow_pointwise
#print axioms actual_highRow_mean
end
end ChernFive
