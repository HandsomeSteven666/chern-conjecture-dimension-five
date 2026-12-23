import HighRowActualBridge
import RawGraphLoopWitness
import ActualSymJetNormControl
open scoped BigOperators Matrix Topology ContDiff RealInnerProductSpace
open Filter
namespace ChernFive
noncomputable section
set_option maxHeartbeats 60000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [CompleteSpace H]
theorem highRowRaw_loop_power (g : HighGraphRow) (h : highGraphCheck g=true)
    (e : Fin g.edges.length) (hloop : (highRowRaw g h).left e=(highRowRaw g h).right e) : 1≤(highRowRaw g h).power e := by
  have hv := congrArg Fin.val hloop
  have he : (g.edges.get e).1=(g.edges.get e).2.1 := by
    simpa [highRowRaw,rawOfCode,highRowCode,List.getD,e.isLt] using hv
  have hp := (highGraphCheck_sound g h).2.2.1 (g.edges.get e) (List.get_mem _ _)
  have hpow := hp.2.2.2 he
  have hh : (highRowRaw g h).power e=(g.edges.get e).2.2 := by
    simp [highRowRaw,rawOfCode,highRowCode,List.getD,e.isLt]
  rw [hh]
  omega
theorem highRowKindCount (g : HighGraphRow) (h : highGraphCheck g=true) (k : ℕ) :
    ((Finset.univ : Finset (Fin g.kinds.length)).filter (fun v=>(highRowRaw g h).kind v=k)).card=g.kinds.count k := by
  have hkind : (fun v : Fin g.kinds.length=>(highRowRaw g h).kind v=k)=
      (fun v=>g.kinds.get v=k) := by
    funext v
    simp [highRowRaw,rawOfCode,highRowCode,List.getD,v.isLt]
  have hfilter : (Finset.univ.filter (fun v=>(highRowRaw g h).kind v=k))=
      (Finset.univ.filter (fun v : Fin g.kinds.length=>g.kinds.get v=k)) := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact Iff.of_eq (congrFun hkind v)
  rw [hfilter]
  let p : Fin g.kinds.length→Bool := fun v=>decide (g.kinds.get v=k)
  have hh : ((List.finRange g.kinds.length).filter p).toFinset =
    (Finset.univ.filter (fun v=>g.kinds.get v=k)) := by
    ext v;simp [p,List.mem_filter,List.mem_finRange]
  rw [←hh,List.toFinset_card_of_nodup ((List.nodup_finRange _).filter p)]
  unfold p
  rw [filter_finRange_get_length g.kinds (fun i=>decide (i=k))]
  simp [List.count_eq_countP,List.countP_eq_length_filter,beq_iff_eq]
  have hpEq : (fun i : Nat=>decide (i=k))=(fun i=>i==k) := by
    funext i;by_cases hi:i=k <;> simp [hi]
  rw [hpEq]
theorem highRow_actual_bound (g : HighGraphRow) (h : highGraphCheck g=true) (hp : highRowSignEven g=true)
    (F ν : Coord5→H) (x : Coord5) (hdim : Module.finrank ℝ H=7)
    (hF : ∀ᶠ y in 𝓝 x,ContDiffAt ℝ ∞ F y) (hI : ∀ᶠ y in 𝓝 x,Function.Injective (fderiv ℝ F y))
    (hS : ∀ᶠ y in 𝓝 x,⟪F y,F y⟫=1) (hν : smoothLocalNormal F ν x)
    (hmin : localMeanCurvatureScalar F ν=ᶠ[𝓝 x] fun _=>0) (S : ℝ) (hconst : shapeJetNorm F ν 0=ᶠ[𝓝 x] fun _=>S)
    (h0 : ∀ a b c,actualΓ F x a b c=0) (hgi : ∀ a b,invChartMetric F x a b=kd a b)
    (l : Ix→ℝ) (hl : ∀ a b,shape2 F ν x a b=shape l a b) (c : ℝ) (hc : c^2*S=1) (hb : 5*c^2≤1) :
    |(highRowScalarRule (H:=H) g h hp c).value F ν x|≤
      (5:ℝ)^(g.kinds.count 4)*(Real.sqrt (c^8*shapeWNorm F ν x))^(g.kinds.count 5) := by
  rw [highRowScalarRule_principal g h hp c F ν x hdim hF hI hS hν hgi l hl,abs_mul]
  let C := highActualComponent (scaledT c (shape3 F ν x)) (symFourth (scaledU c (shape4 F ν x))) (normalizedSymJet c F ν 3 x)
  let G := highRowRaw g h
  let w := Real.sqrt (c^8*shapeWNorm F ν x)
  let B : Fin g.kinds.length→ℝ := fun v=>
    (if G.kind v=4 then 5 else 1)*(if G.kind v=5 then w else 1)
  have hm : moment (fun i=>c*l i) 2=1 := by
    change moment (scaledPrincipal c l) 2=1
    rw [scaled_moment2,←(principal_moment_real F ν x l hgi hl).2,hconst.self_of_nhds];exact hc
  have hTV := actual_normalized_TV_norms F ν x hdim hF hI hS hν hmin S hconst h0 hgi l hl c hc hb
  have hW2 : tensorNormSq (normalizedSymJet c F ν 3 x)=w^2 := by
    rw [normalizedSymJet_W_sq c F ν x hgi]
    unfold w
    rw [Real.sq_sqrt]
    rw [←normalizedSymJet_W_sq c F ν x hgi]
    unfold tensorNormSq
    exact Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hB : ∀ v,0≤B v := by
    intro v;unfold B;split <;> split <;> positivity
  have hN : ∀ v : Fin g.kinds.length,
      (∑ y : Fin (G.kind v)→Ix,(C (G.kind v) (List.ofFn y))^2)≤(B v)^2 := by
    intro v
    have hR := highRowOrder_range g h v
    have hkind := highRowOrder_kind g h v
    change G.kind v=2+highRowOrder g h v at hkind
    have hC : ∀ i : Fin (2+highRowOrder g h v)→Ix,
      normalizedSymJet c F ν (highRowOrder g h v) x i =
        C (2+highRowOrder g h v) (List.ofFn i) :=
      normalizedSymJet_highActualComponent c F ν x hdim hF hI hS hν _ hR
    unfold B
    rw [hkind]
    simp_rw [←hC]
    rcases hR with hr|hr|hr
    · rw [hr];norm_num
      exact hTV.1
    · rw [hr];norm_num
      exact hTV.2
    · rw [hr];norm_num
      exact hW2.le
  have hlo := raw_graph_frobenius_loops G (fun v=>(highRowRaw_valence g h v).symm) (fun i=>c*l i) C
    (highRowRaw_loop_power g h) hm B hB hN
  have hProd : (∏ v,B v)=(5:ℝ)^(g.kinds.count 4)*w^(g.kinds.count 5) := by
    unfold B G
    rw [Finset.prod_mul_distrib]
    simp only [Finset.prod_ite,Finset.prod_const,Finset.prod_const_one,one_pow,mul_one,highRowKindCount g h]
  have htrace := traceProduct_bound _ hm g.traces (fun r hr=> (by have hh := (highGraphCheck_sound g h).1 r hr; omega))
  calc
    _ ≤ 1*(∏ v,B v) := mul_le_mul htrace hlo (abs_nonneg _) (by norm_num)
    _ = _ := by rw [one_mul,hProd]
#print axioms highRowRaw_loop_power
#print axioms highRowKindCount
#print axioms highRow_actual_bound
end
end ChernFive
