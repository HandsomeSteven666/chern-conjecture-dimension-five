import TopologyPathWitness
import GramRadixPacket4Data
import Mathlib.Tactic.FinCases
namespace ChernFive.GramRadixPacket4TopologyWitness
open ChernFive.GramRadixPacket4
open scoped BigOperators
set_option maxRecDepth 3500
set_option maxHeartbeats 50000
def A : OpenEinsteinWord (Fin 3) (Fin 3) (Fin 3) (Fin 1) :=
  ⟨(fun e=>#[Sum.inr (2:Fin 3),Sum.inr (0:Fin 3),Sum.inl (1:Fin 3)][e.val]!),
    (fun e=>#[Sum.inr (1:Fin 3),Sum.inl (0:Fin 3),Sum.inl (2:Fin 3)][e.val]!),fun _=>0,
    (fun v=>#[3][v.val]!), (fun v=>#[[Sum.inl (0:Fin 3),Sum.inl (1:Fin 3),Sum.inl (2:Fin 3)]][v.val]!)⟩
def AOwner (i : Fin 3) : Fin 1 := #[(0:Fin 1),(0:Fin 1),(0:Fin 1)][i.val]!
def B : OpenEinsteinWord (Fin 3) (Fin 3) (Fin 3) (Fin 1) :=
  ⟨(fun e=>#[Sum.inr (2:Fin 3),Sum.inr (1:Fin 3),Sum.inl (1:Fin 3)][e.val]!),
    (fun e=>#[Sum.inl (0:Fin 3),Sum.inr (0:Fin 3),Sum.inl (2:Fin 3)][e.val]!),fun _=>0,
    (fun v=>#[3][v.val]!), (fun v=>#[[Sum.inl (0:Fin 3),Sum.inl (1:Fin 3),Sum.inl (2:Fin 3)]][v.val]!)⟩
def BOwner (i : Fin 3) : Fin 1 := #[(0:Fin 1),(0:Fin 1),(0:Fin 1)][i.val]!
abbrev Label := (Fin 3⊕Fin 3)⊕Fin 3
abbrev Atom := Fin 3⊕Fin 3
def φ (a : Label) : Fin 3 := match a with
  | Sum.inl (Sum.inl i)=>#[(2:Fin 3),(0:Fin 3),(0:Fin 3)][i.val]!
  | Sum.inl (Sum.inr i)=>#[(2:Fin 3),(1:Fin 3),(1:Fin 3)][i.val]!
  | Sum.inr i=>#[(2:Fin 3),(2:Fin 3),(2:Fin 3)][i.val]!
def rep (j : Fin 3) : Label := #[Sum.inl (Sum.inl (1:Fin 3)),Sum.inl (Sum.inr (1:Fin 3)),Sum.inl (Sum.inl (0:Fin 3))][j.val]!
def paths (a : Label) : List Atom := match a with
  | Sum.inl (Sum.inl i)=>#[[],[],[Sum.inl (2:Fin 3)]][i.val]!
  | Sum.inl (Sum.inr i)=>#[[Sum.inr (0:Fin 3),Sum.inl (0:Fin 3),Sum.inr (1:Fin 3),Sum.inl (1:Fin 3)],[],[Sum.inr (2:Fin 3)]][i.val]!
  | Sum.inr i=>#[[Sum.inl (1:Fin 3)],[Sum.inr (1:Fin 3),Sum.inl (1:Fin 3)],[Sum.inl (0:Fin 3),Sum.inr (1:Fin 3),Sum.inl (1:Fin 3)]][i.val]!
theorem hrep : ∀ j,φ (rep j)=j := by intro j;fin_cases j <;> rfl
theorem hedge : ∀ e,φ ((joinOpenWords A B).left e)=φ ((joinOpenWords A B).right e) := by rintro (i|i) <;> fin_cases i <;> rfl
theorem hpaths : ∀ a,followTopology (joinOpenWords A B) a (paths a)=some (rep (φ a)) := by rintro ((i|i)|i) <;> fin_cases i <;> rfl
theorem actualTopologyPaths : ∀ a,Relation.EqvGen (edgeConstraint (joinOpenWords A B)) a (rep (φ a)) := topologyPathTable_sound _ _ _ _ hpaths
def leftMapped (e : Fin 3) : Fin 3 := φ (joinOpenLeft (A.left e))
def rightMapped (e : Fin 3) : Fin 3 := φ (joinOpenRight (B.left e))
theorem leftMapped_exact : ∀ e,leftMapped e=#[(2:Fin 3),(2:Fin 3),(0:Fin 3)][e.val]! := by intro e;fin_cases e <;> rfl
theorem rightMapped_exact : ∀ e,rightMapped e=#[(2:Fin 3),(2:Fin 3),(1:Fin 3)][e.val]! := by intro e;fin_cases e <;> rfl
def traceDegrees : List Nat := [3,4,5]
def sourceTraceL : List (List Nat) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[3],[3],[3],[4],[],[],[],[],[],[],[],[],[],[],[],[],[3],[3],[3],[3],[3],[3],[3],[3],[3],[3,3],[4],[4],[4],[4],[4],[4],[5],[5],[5]]
def sourcePowerL : List (List Nat) := [[0,0,2],[0,0,4],[0,1,3],[0,2,2],[1,0,3],[1,1,2],[2,0,2],[0,2,4],[0,3,3],[0,4,2],[1,1,4],[1,2,3],[1,3,2],[2,0,4],[2,1,3],[2,2,2],[3,0,3],[3,1,2],[4,0,2],[0,0,3],[0,1,2],[1,0,2],[0,0,2],[0,4,4],[1,3,4],[1,4,3],[2,2,4],[2,3,3],[2,4,2],[3,1,4],[3,2,3],[3,3,2],[4,0,4],[4,1,3],[4,2,2],[0,1,4],[0,2,3],[0,3,2],[1,0,4],[1,1,3],[1,2,2],[2,0,3],[2,1,2],[3,0,2],[0,0,2],[0,0,4],[0,1,3],[0,2,2],[1,0,3],[1,1,2],[2,0,2],[0,0,3],[0,1,2],[1,0,2]]
def calcL : List (List Nat) := (sourceTraceL.zip sourcePowerL).map (fun a=>
  (traceDegrees.map fun t=>a.1.count t)++mappedPowerList leftMapped (fun e : Fin 3=>a.2.getD e.val 0))
theorem sourceMapL : calcL=(origX.map Prod.fst) := by rfl
def sourceTraceR : List (List Nat) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[3],[3],[3],[4],[],[],[],[],[],[],[],[],[],[],[],[],[3],[3],[3],[3],[3],[3],[3],[3],[3],[3,3],[4],[4],[4],[4],[4],[4],[5],[5],[5]]
def sourcePowerR : List (List Nat) := [[0,0,2],[0,0,4],[1,0,3],[2,0,2],[0,1,3],[1,1,2],[0,2,2],[2,0,4],[3,0,3],[4,0,2],[1,1,4],[2,1,3],[3,1,2],[0,2,4],[1,2,3],[2,2,2],[0,3,3],[1,3,2],[0,4,2],[0,0,3],[1,0,2],[0,1,2],[0,0,2],[4,0,4],[3,1,4],[4,1,3],[2,2,4],[3,2,3],[4,2,2],[1,3,4],[2,3,3],[3,3,2],[0,4,4],[1,4,3],[2,4,2],[1,0,4],[2,0,3],[3,0,2],[0,1,4],[1,1,3],[2,1,2],[0,2,3],[1,2,2],[0,3,2],[0,0,2],[0,0,4],[1,0,3],[2,0,2],[0,1,3],[1,1,2],[0,2,2],[0,0,3],[1,0,2],[0,1,2]]
def calcR : List (List Nat) := (sourceTraceR.zip sourcePowerR).map (fun a=>
  (traceDegrees.map fun t=>a.1.count t)++mappedPowerList rightMapped (fun e : Fin 3=>a.2.getD e.val 0))
theorem sourceMapR : calcR=(origY.map Prod.fst) := by rfl
theorem allPowerPairs (p : Fin 3→Nat) (q : Fin 3→Nat) (l : Ix→ℝ) (c : Nat→List Ix→ℝ) :
    (∑ z,openEinsteinEval (openWordWithPower A p) l c z*openEinsteinEval (openWordWithPower B q) l c z)=
      evalGraph ⟨fun j=>leftComponentPower A φ p j+rightComponentPower B φ q j,
        (joinOpenWords A B).kind,fun v=>((joinOpenWords A B).slots v).map φ⟩ l c :=
  topologyPair_factorization A B p q φ rep hrep hedge actualTopologyPaths l c
#print axioms actualTopologyPaths
#print axioms sourceMapL
#print axioms sourceMapR
#print axioms allPowerPairs
end ChernFive.GramRadixPacket4TopologyWitness
