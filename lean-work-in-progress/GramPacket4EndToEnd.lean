import GramPacket4Semantic
import GramPacket4SourceRows
open scoped BigOperators
namespace ChernFive.GramRadixPacket4TopologyWitness
open ChernFive.GramRadixPacket4
noncomputable section
set_option maxHeartbeats 100000
set_option maxRecDepth 10000
def sourceRadixL (r : SourceRow) : RadixTerm :=
  (leftKey (sourceTrace r) (fun e=>(sourcePowers r).getD e.val 0),sourceCoeff r)
def sourceRadixR (r : SourceRow) : RadixTerm :=
  (rightKey (sourceTrace r) (fun e=>(sourcePowers r).getD e.val 0),sourceCoeff r)
theorem sourceRadixL_exact : sourceRowsL.map sourceRadixL=origX := by rfl
theorem sourceRadixR_exact : sourceRowsR.map sourceRadixR=origY := by rfl
def traceOk (r : SourceRow) : Bool := (sourceTrace r).all (fun d=>decide (d=3∨d=4∨d=5))
theorem sourceL_traceOk : sourceRowsL.all traceOk=true := by rfl
theorem sourceR_traceOk : sourceRowsR.all traceOk=true := by rfl
theorem traceOk_sound (r : SourceRow) (h : traceOk r=true) : ∀ d∈sourceTrace r,d=3∨d=4∨d=5 := by
  unfold traceOk at h
  simpa only [List.all_eq_true,decide_eq_true_eq] using h
def sourceLVal (l : Ix→ℝ) (C : Nat→List Ix→ℝ) (r : SourceRow) (z : Fin 3→Ix) : ℝ :=
  (sourceCoeff r:ℝ)*(traceProduct l (sourceTrace r)*
    openEinsteinEval (openWordWithPower A (fun e=>(sourcePowers r).getD e.val 0)) l C z)
def sourceRVal (l : Ix→ℝ) (C : Nat→List Ix→ℝ) (r : SourceRow) (z : Fin 3→Ix) : ℝ :=
  (sourceCoeff r:ℝ)*(traceProduct l (sourceTrace r)*
    openEinsteinEval (openWordWithPower B (fun e=>(sourcePowers r).getD e.val 0)) l C z)
theorem sourcePair_eval (l : Ix→ℝ) (C : Nat→List Ix→ℝ) (r s : SourceRow) (hr : traceOk r=true) (hs : traceOk s=true) :
    radixTermVal (packetEval l C) (radixAdd (sourceRadixL r).1 (sourceRadixR s).1,(sourceRadixL r).2*(sourceRadixR s).2)=
      ∑ z,sourceLVal l C r z*sourceRVal l C s z := by
  unfold radixTermVal sourceRadixL sourceRadixR
  dsimp only
  rw [packetKey_semantics l C _ _ _ _ (traceOk_sound r hr) (traceOk_sound s hs),Int.cast_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  unfold sourceLVal sourceRVal
  ring
theorem sourcePair_sum (l : Ix→ℝ) (C : Nat→List Ix→ℝ) (L R : List SourceRow)
    (hL : L.all traceOk=true) (hR : R.all traceOk=true) :
    radixTermSum (packetEval l C) (originalRadixProduct (L.map sourceRadixL) (R.map sourceRadixR))=
      ∑ z,(L.map (fun r=>sourceLVal l C r z)).sum*(R.map (fun s=>sourceRVal l C s z)).sum := by
  induction L with
  | nil=>simp [radixTermSum,originalRadixProduct]
  | cons r L ih=>
    have hh : traceOk r=true ∧ L.all traceOk=true := by simpa using hL
    have hrest := ih hh.2
    unfold radixTermSum originalRadixProduct at *
    simp only [List.map_cons,List.flatMap_cons,List.map_append,List.sum_append]
    rw [hrest]
    have hfirst : ((List.map (radixTermVal (packetEval l C))
      ((List.map sourceRadixR R).map (fun y=>(radixAdd (sourceRadixL r).1 y.1,(sourceRadixL r).2*y.2)))).sum)=
      ∑ z,sourceLVal l C r z*(R.map (fun s=>sourceRVal l C s z)).sum := by
      clear ih hrest
      induction R with
      | nil=>simp
      | cons s R ihR=>
        have hs : traceOk s=true ∧ R.all traceOk=true := by simpa using hR
        simp only [List.map_cons,List.sum_cons]
        rw [sourcePair_eval l C r s hh.1 hs.1,ihR hs.2]
        simp_rw [mul_add,Finset.sum_add_distrib]
    rw [hfirst,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    simp only [List.sum_cons]
    ring
theorem source_packet_inner_product (l : Ix→ℝ) (C : Nat→List Ix→ℝ) :
    intSum (fun i=>packetEval l C (radixDecode bases i)) result=
      ∑ z,(sourceRowsL.map (fun r=>sourceLVal l C r z)).sum*
        (sourceRowsR.map (fun s=>sourceRVal l C s z)).sum := by
  rw [exact_packet_sparse_eval l C,←sourceRadixL_exact,←sourceRadixR_exact]
  exact sourcePair_sum l C sourceRowsL sourceRowsR sourceL_traceOk sourceR_traceOk
#print axioms source_packet_inner_product
end
end ChernFive.GramRadixPacket4TopologyWitness
