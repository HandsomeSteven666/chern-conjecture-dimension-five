import GramRadixPacket4Fast
import GramPacket4CanonicalData
import MixedRadixSound
namespace ChernFive.GramRadixPacket4
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
/-- Exact integer polynomial equality for the actual regenerated 54-by-54
source packet, independent of the unreconstructed geometric modules. -/
theorem regenerated_packet_arithmetic (v : List Nat→ℝ) :
    intSum (fun i=>v (radixDecode bases i)) result=
      radixTermSum v (originalRadixProduct origX origY) :=
  sparseRadixProductCheckFast_sound _ _ _ _ _ _ _ _ _ checkedFast

def canonicalDigitsArithmetic (v : List Nat) : List Nat :=
  [v.getD 0 0,v.getD 1 0,v.getD 2 0,min (v.getD 3 0) (v.getD 4 0),v.getD 5 0,max (v.getD 3 0) (v.getD 4 0)]
def canonicalSparseArithmetic : List SparseTerm :=
  result.map fun kv=>(radixEncode canonicalBases (canonicalDigitsArithmetic (radixDecode bases kv.1)),kv.2)
theorem canonicalArithmeticValid :
    result.all (fun kv=>radixValid canonicalBases (canonicalDigitsArithmetic (radixDecode bases kv.1)))=true := by rfl
theorem canonicalArithmeticCheck : checkIntEqual canonicalSparseArithmetic sourceCanonicalResult=true := by rfl
/-- The 253 sparse coefficient keys exactly aggregate to 167 decoded
canonical keys. A separate graph relabeling proof is still required to
identify this arithmetic expression with actual geometry. -/
theorem regenerated_canonical_arithmetic (v : List Nat→ℝ) :
    intSum (fun i=>v (canonicalDigitsArithmetic (radixDecode bases i))) result=
      intSum (fun i=>v (radixDecode canonicalBases i)) sourceCanonicalResult := by
  rw [←checkIntEqual_sound (fun i=>v (radixDecode canonicalBases i)) _ _ canonicalArithmeticCheck]
  unfold canonicalSparseArithmetic intSum
  rw [List.map_map]
  congr 1
#print axioms regenerated_packet_arithmetic
#print axioms canonicalArithmeticCheck
#print axioms regenerated_canonical_arithmetic
end
end ChernFive.GramRadixPacket4
