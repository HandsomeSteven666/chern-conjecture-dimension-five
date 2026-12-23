import SparseIntKernel
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace ChernFive
noncomputable section
set_option maxHeartbeats 50000

def intVal (v : ℕ→ℝ) (p : ℕ×ℤ) : ℝ := (p.2:ℝ)*v p.1
def intSum (v : ℕ→ℝ) (xs : List (ℕ×ℤ)) : ℝ := (xs.map (intVal v)).sum

theorem intSum_perm (v : ℕ→ℝ) {xs ys : List (ℕ×ℤ)} (h : xs.Perm ys) :
    intSum v xs=intSum v ys := (h.map (intVal v)).sum_eq

theorem scanInt_sound (v : ℕ→ℝ) (xs : List (ℕ×ℤ)) (k : ℕ) (a : ℤ)
    (h : scanInt k a xs=true) : intSum v ((k,a)::xs)=0 := by
  induction xs generalizing k a with
  | nil=>
    have ha : a=0 := by simpa [scanInt] using h
    simp [ha,intSum,intVal]
  | cons p xs ih=>
    rcases p with ⟨j,b⟩
    by_cases he:k=j
    · subst j
      have hh : scanInt k (a+b) xs=true := by simpa [scanInt] using h
      have hsum := ih k (a+b) hh
      change ((a+b:ℤ):ℝ)*v k+intSum v xs=0 at hsum
      change (a:ℝ)*v k+((b:ℝ)*v k+intSum v xs)=0
      push_cast at hsum
      linarith only [hsum]
    · have hh : a=0 ∧ scanInt j b xs=true := by simpa [scanInt,he] using h
      have hsum := ih j b hh.2
      change (a:ℝ)*v k+intSum v ((j,b)::xs)=0
      rw [hh.1,hsum]
      simp

theorem mergeIntFuel_perm (n : Nat) (xs ys : List (ℕ×ℤ)) :
    (mergeIntFuel n xs ys).Perm (xs++ys) := by
  induction n generalizing xs ys with
  | zero=>rfl
  | succ n ih=>
    cases xs with
    | nil=>simp [mergeIntFuel]
    | cons x xs=>
      cases ys with
      | nil=>simp [mergeIntFuel]
      | cons y ys=>
        simp only [mergeIntFuel]
        split
        · exact (ih xs (y::ys)).cons x
        · exact ((ih (x::xs) ys).cons y).trans (List.perm_middle (a:=y) (l₁:=x::xs) (l₂:=ys)).symm

theorem mergeIntRuns_perm : ∀ xs : List (List (Nat×Int)), (mergeIntRuns xs).flatten.Perm xs.flatten
  | []=>by rfl
  | [x]=>by rfl
  | x::y::zs=>by
    change (mergeIntFuel (x.length+y.length) x y++(mergeIntRuns zs).flatten).Perm (x++(y++zs.flatten))
    rw [←List.append_assoc]
    exact (mergeIntFuel_perm _ _ _).append (mergeIntRuns_perm zs)
theorem sortIntRuns_perm (n : Nat) (xs : List (List (Nat×Int))) : (sortIntRuns n xs).Perm xs.flatten := by
  induction n generalizing xs with
  | zero=>rfl
  | succ n ih=>
    cases xs with
    | nil=>rfl
    | cons x xs=>
      cases xs with
      | nil=>simp [sortIntRuns]
      | cons y zs=>
        change (sortIntRuns n (mergeIntRuns (x::y::zs))).Perm (x::y::zs).flatten
        exact (ih _).trans (mergeIntRuns_perm _)
theorem sortInt_perm (xs : List (Nat×Int)) : (sortInt xs).Perm xs := by
  unfold sortInt
  have h := sortIntRuns_perm xs.length (xs.map fun x=>[x])
  have he : (xs.map fun x=>[x]).flatten=xs := by
    clear h
    induction xs with
    | nil=>rfl
    | cons x xs ih=>simp [ih]
  rwa [he] at h
theorem checkIntZero_sound (v : ℕ→ℝ) (xs : List (ℕ×ℤ)) (h : checkIntZero xs=true) : intSum v xs=0 := by
  have hp := intSum_perm v (sortInt_perm xs)
  rw [←hp]
  unfold checkIntZero at h
  split at h
  next e => simpa [e,intSum]
  next k a ys e =>
    rw [e]
    exact scanInt_sound v ys k a h
theorem intSum_append (v : ℕ→ℝ) (xs ys : List (ℕ×ℤ)) : intSum v (xs++ys)=intSum v xs+intSum v ys := by simp [intSum]
theorem intSum_neg (v : ℕ→ℝ) (xs : List (ℕ×ℤ)) : intSum v (xs.map (fun p=>(p.1,-p.2)))= -intSum v xs := by
  induction xs with
  | nil => simp [intSum]
  | cons p xs ih =>
    rcases p with ⟨k,a⟩
    change ((-a:ℤ):ℝ)*v k+intSum v (xs.map fun p=>(p.1,-p.2))= -((a:ℝ)*v k+intSum v xs)
    rw [ih,Int.cast_neg,neg_mul]
    ring
theorem checkIntEqual_sound (v : ℕ→ℝ) (xs ys : List (ℕ×ℤ)) (h : checkIntEqual xs ys=true) :
    intSum v xs=intSum v ys := by
  have h' := checkIntZero_sound v _ h
  rw [intSum_append,intSum_neg] at h'
  linarith
#print axioms checkIntEqual_sound
end
end ChernFive
