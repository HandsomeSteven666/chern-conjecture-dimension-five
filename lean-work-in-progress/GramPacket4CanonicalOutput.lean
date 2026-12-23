import GramPacket4Canonical
import GramPacket4CanonicalData
import MixedRadixSound
namespace ChernFive.GramRadixPacket4TopologyWitness
open ChernFive.GramRadixPacket4
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def canonDigits (v : List Nat) : List Nat :=
  [v.getD 0 0,v.getD 1 0,v.getD 2 0,min (v.getD 3 0) (v.getD 4 0),v.getD 5 0,max (v.getD 3 0) (v.getD 4 0)]
def mappedCanonicalResult : List SparseTerm :=
  result.map fun kv=>(radixEncode canonicalBases (canonDigits (radixDecode bases kv.1)),kv.2)
theorem mappedCanonicalValid :
    result.all (fun kv=>radixValid canonicalBases (canonDigits (radixDecode bases kv.1)))=true := by rfl
theorem canonicalResultCheck :
    checkIntEqual mappedCanonicalResult sourceCanonicalResult=true := by rfl
def canonEval (l : Ix→ℝ) (C : Nat→List Ix→ℝ) (v : List Nat) : ℝ :=
  trace345Eval l v*evalGraph (rawTensorGraph
    (⟨fun _=>3,fun i=>v.getD (3+i.val) 0,fun i=>#[0,0,1][i.val]!,fun i=>#[0,1,1][i.val]!⟩ : RawGraph 3 2)) l C
theorem packetEval_canonDigits (l : Ix→ℝ) (C : Nat→List Ix→ℝ) (v : List Nat)
    (hc : ∀ r a b,a.Perm b→C r a=C r b) :
    packetEval l C v=canonEval l C (canonDigits v) := by
  rw [packetEval_canonical l C v hc]
  unfold canonEval
  congr 1
theorem source_canonical_output (l : Ix→ℝ) (C : Nat→List Ix→ℝ)
    (hc : ∀ r a b,a.Perm b→C r a=C r b) :
    intSum (fun i=>packetEval l C (radixDecode bases i)) result=
    intSum (fun i=>canonEval l C (radixDecode canonicalBases i)) sourceCanonicalResult := by
  rw [←checkIntEqual_sound (fun i=>canonEval l C (radixDecode canonicalBases i)) _ _ canonicalResultCheck]
  unfold mappedCanonicalResult intSum
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro kv hk
  have hh := (List.all_eq_true.mp mappedCanonicalValid) kv hk
  simp only [Function.comp_apply,intVal,radixDecode_encode _ _ hh]
  rw [packetEval_canonDigits l C _ hc]
#print axioms canonicalResultCheck
#print axioms source_canonical_output
end
end ChernFive.GramRadixPacket4TopologyWitness
