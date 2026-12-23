import ActualGraphComponents
import ActualShapeVSym
open scoped BigOperators Matrix Topology ContDiff RealInnerProductSpace
open Filter
namespace ChernFive
noncomputable section
set_option maxHeartbeats 45000
set_option maxRecDepth 3500
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [CompleteSpace H]
def graphTuple5 (a b c d e : Ix) : Fin 5→Ix := Fin.cons a (Fin.cons b (Fin.cons c (tuple2 d e)))
def component5 (W : (Fin 5→Ix)→ℝ) : List Ix→ℝ
  | [a,b,c,d,e]=>W (graphTuple5 a b c d e)
  | _=>0
def highActualComponent (T : Three) (V : Fourth) (W : (Fin 5→Ix)→ℝ) (r : ℕ) (xs : List Ix) : ℝ :=
  if r=5 then component5 W xs else actualComponent T V r xs
theorem component5_swap (W : (Fin 5→Ix)→ℝ) (hW : ∀ i (g : Equiv.Perm (Fin 5)),W (i∘g)=W i)
    (pre tail : List Ix) (a b : Ix) : component5 W (pre++a::b::tail)=component5 W (pre++b::a::tail) := by
  have h0 (a b c d e : Ix) : W (graphTuple5 a b c d e)=W (graphTuple5 b a c d e) := by
    have he : graphTuple5 a b c d e∘Equiv.swap 0 1=graphTuple5 b a c d e := by funext j;fin_cases j <;> rfl
    rw [←he,hW]
  have h1 (a b c d e : Ix) : W (graphTuple5 a b c d e)=W (graphTuple5 a c b d e) := by
    have he : graphTuple5 a b c d e∘Equiv.swap 1 2=graphTuple5 a c b d e := by funext j;fin_cases j <;> rfl
    rw [←he,hW]
  have h2 (a b c d e : Ix) : W (graphTuple5 a b c d e)=W (graphTuple5 a b d c e) := by
    have he : graphTuple5 a b c d e∘Equiv.swap 2 3=graphTuple5 a b d c e := by funext j;fin_cases j <;> rfl
    rw [←he,hW]
  have h3 (a b c d e : Ix) : W (graphTuple5 a b c d e)=W (graphTuple5 a b c e d) := by
    have he : graphTuple5 a b c d e∘Equiv.swap 3 4=graphTuple5 a b c e d := by funext j;fin_cases j <;> rfl
    rw [←he,hW]
  rcases pre with _|⟨p,pre⟩
  · rcases tail with _|⟨q,tail⟩
    · rfl
    · rcases tail with _|⟨r,tail⟩
      · rfl
      · rcases tail with _|⟨s,tail⟩
        · rfl
        · cases tail
          · exact h0 _ _ _ _ _
          · rfl
  · rcases pre with _|⟨q,pre⟩
    · rcases tail with _|⟨r,tail⟩
      · rfl
      · rcases tail with _|⟨s,tail⟩
        · rfl
        · cases tail
          · exact h1 _ _ _ _ _
          · rfl
    · rcases pre with _|⟨r,pre⟩
      · rcases tail with _|⟨s,tail⟩
        · rfl
        · cases tail
          · exact h2 _ _ _ _ _
          · rfl
      · rcases pre with _|⟨s,pre⟩
        · cases tail
          · exact h3 _ _ _ _ _
          · rfl
        · rcases pre with _|⟨t,pre⟩
          · cases tail <;> rfl
          · cases pre <;> rfl
theorem highActualComponent_perm (T : Three) (V : Fourth) (W : (Fin 5→Ix)→ℝ)
    (hT12 : ∀ i j k,T i j k=T j i k) (hT23 : ∀ i j k,T i j k=T i k j)
    (hV12 : ∀ i j k t,V i j k t=V j i k t) (hV23 : ∀ i j k t,V i j k t=V i k j t)
    (hV34 : ∀ i j k t,V i j k t=V i j t k) (hW : ∀ i (g : Equiv.Perm (Fin 5)),W (i∘g)=W i) :
    ∀ r a b,a.Perm b→highActualComponent T V W r a=highActualComponent T V W r b := by
  intro r a b hab
  unfold highActualComponent
  by_cases h:r=5
  · simp only [h,if_true]
    have h := component_perm_of_swap (component5 W) (component5_swap W hW) a b hab []
    simpa using h
  · simp only [h,if_false]
    exact actualComponent_perm T V hT12 hT23 hV12 hV23 hV34 r a b hab
theorem normalizedSymJet_highActualComponent (c : ℝ) (F ν : Coord5→H) (x : Coord5) (hdim : Module.finrank ℝ H=7)
    (hF : ∀ᶠ y in 𝓝 x,ContDiffAt ℝ ∞ F y) (hI : ∀ᶠ y in 𝓝 x,Function.Injective (fderiv ℝ F y))
    (hS : ∀ᶠ y in 𝓝 x,⟪F y,F y⟫=1) (hν : smoothLocalNormal F ν x)
    (r : ℕ) (hr : r=1∨r=2∨r=3) (i : Fin (2+r)→Ix) :
    normalizedSymJet c F ν r x i=highActualComponent (scaledT c (shape3 F ν x))
      (symFourth (scaledU c (shape4 F ν x))) (normalizedSymJet c F ν 3 x) (2+r) (List.ofFn i) := by
  rcases hr with h|h|h
  · subst r
    rw [normalizedSymJet_actualComponent c F ν x hdim hF hI hS hν 1 (Or.inl rfl)]
    simp [highActualComponent]
  · subst r
    rw [normalizedSymJet_actualComponent c F ν x hdim hF hI hS hν 2 (Or.inr rfl)]
    simp [highActualComponent]
  · subst r
    simp only [highActualComponent,show 2+3=5 from rfl,if_true]
    simp only [List.ofFn_succ,List.ofFn_zero,component5]
    congr 1
    funext j;fin_cases j <;> rfl
theorem normalizedSymJet_W_perm (c : ℝ) (F ν : Coord5→H) (x : Coord5) (i : Fin 5→Ix) (g : Equiv.Perm (Fin 5)) :
    normalizedSymJet c F ν 3 x (i∘g)=normalizedSymJet c F ν 3 x i := by unfold normalizedSymJet;rw [symAvg_input_perm]
#print axioms highActualComponent_perm
#print axioms normalizedSymJet_highActualComponent
#print axioms normalizedSymJet_W_perm
end
end ChernFive
