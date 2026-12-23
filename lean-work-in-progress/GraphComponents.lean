import GraphSemantics
import LaplaceSlots
namespace ChernFive
noncomputable section
def component3 (T : Three) : List Ix→ℝ
  | [i,j,k] => T i j k
  | _ => 0
def component4 (V : Fourth) : List Ix→ℝ
  | [i,j,k,t] => V i j k t
  | _ => 0
theorem component3_swap (T : Three)
    (h12 : ∀ i j k,T i j k=T j i k)
    (h23 : ∀ i j k,T i j k=T i k j)
    (pre tail : List Ix) (a b : Ix) :
    component3 T (pre++a::b::tail)=component3 T (pre++b::a::tail) := by
  rcases pre with _|⟨p,pre⟩
  · rcases tail with _|⟨q,tail⟩
    · rfl
    · rcases tail with _|⟨r,tail⟩
      · exact h12 _ _ _
      · rfl
  · rcases pre with _|⟨q,pre⟩
    · rcases tail with _|⟨r,tail⟩
      · exact h23 _ _ _
      · rfl
    · rcases pre with _|⟨r,pre⟩
      · rfl
      · cases pre <;> rfl
theorem component4_swap (V : Fourth)
    (h12 : ∀ i j k t,V i j k t=V j i k t)
    (h23 : ∀ i j k t,V i j k t=V i k j t)
    (h34 : ∀ i j k t,V i j k t=V i j t k)
    (pre tail : List Ix) (a b : Ix) :
    component4 V (pre++a::b::tail)=component4 V (pre++b::a::tail) := by
  rcases pre with _|⟨p,pre⟩
  · rcases tail with _|⟨q,tail⟩
    · rfl
    · rcases tail with _|⟨r,tail⟩
      · rfl
      · rcases tail with _|⟨s,tail⟩
        · exact h12 _ _ _ _
        · rfl
  · rcases pre with _|⟨q,pre⟩
    · rcases tail with _|⟨r,tail⟩
      · rfl
      · rcases tail with _|⟨s,tail⟩
        · exact h23 _ _ _ _
        · rfl
    · rcases pre with _|⟨r,pre⟩
      · rcases tail with _|⟨s,tail⟩
        · exact h34 _ _ _ _
        · rfl
      · rcases pre with _|⟨s,pre⟩
        · rfl
        · cases pre <;> rfl
theorem component_perm_of_swap (f : List Ix→ℝ)
    (hs : ∀ pre tail a b,f (pre++a::b::tail)=f (pre++b::a::tail))
    (a b : List Ix) (hp : a.Perm b) :
    ∀ pre,f (pre++a)=f (pre++b) := by
  induction hp with
  | nil => intro pre; rfl
  | cons a hp ih =>
    intro pre
    simpa using ih (pre++[a])
  | swap a b tail => intro pre; exact hs pre tail b a
  | trans hp1 hp2 ih1 ih2 => intro pre; exact (ih1 pre).trans (ih2 pre)
def actualComponent (T : Three) (V : Fourth) (r : ℕ) (xs : List Ix) : ℝ :=
  if r=3 then component3 T xs else if r=4 then component4 V xs else 0
theorem actualComponent_perm (T : Three) (V : Fourth)
    (hT12 : ∀ i j k,T i j k=T j i k)
    (hT23 : ∀ i j k,T i j k=T i k j)
    (hV12 : ∀ i j k t,V i j k t=V j i k t)
    (hV23 : ∀ i j k t,V i j k t=V i k j t)
    (hV34 : ∀ i j k t,V i j k t=V i j t k) :
    ∀ r a b,a.Perm b→actualComponent T V r a=actualComponent T V r b := by
  intro r a b hp
  have h3 := component_perm_of_swap (component3 T) (component3_swap T hT12 hT23) a b hp []
  have h4 := component_perm_of_swap (component4 V) (component4_swap V hV12 hV23 hV34) a b hp []
  simp only [List.nil_append] at h3 h4
  unfold actualComponent
  rw [h3,h4]
#print axioms actualComponent_perm
end
end ChernFive
