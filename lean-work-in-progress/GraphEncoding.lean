import RawGraph
import SlotEnumeration
namespace ChernFive
noncomputable section
structure GraphCode where
  nv : ℕ
  ne : ℕ
  kinds : List ℕ
  powers : List ℕ
  lhs : List ℕ
  rhs : List ℕ
  deriving Repr
def graphValid (G : GraphCode) : Bool :=
  decide (G.kinds.length=G.nv) && decide (G.powers.length=G.ne) &&
  decide (G.lhs.length=G.ne) && decide (G.rhs.length=G.ne) &&
  G.lhs.all (fun i=>decide (i<G.nv)) && G.rhs.all (fun i=>decide (i<G.nv))
theorem valid_left (G : GraphCode) (hG : graphValid G=true) (e : Fin G.ne) :
    G.lhs.getD e.val 0<G.nv := by
  unfold graphValid at hG
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hG
  have hl : G.lhs.length=G.ne := hG.1.1.1.2
  have hh : ∀ x∈G.lhs,x<G.nv := hG.1.2
  apply hh
  have he : e.val<G.lhs.length := by rw [hl]; exact e.isLt
  simpa [List.getD,he] using (List.getElem_mem (l:=G.lhs) he)
theorem valid_right (G : GraphCode) (hG : graphValid G=true) (e : Fin G.ne) :
    G.rhs.getD e.val 0<G.nv := by
  unfold graphValid at hG
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hG
  have hl : G.rhs.length=G.ne := hG.1.1.2
  have hh : ∀ x∈G.rhs,x<G.nv := hG.2
  apply hh
  have he : e.val<G.rhs.length := by rw [hl]; exact e.isLt
  simpa [List.getD,he] using (List.getElem_mem (l:=G.rhs) he)
def rawOfCode (G : GraphCode) (hG : graphValid G=true) : RawGraph G.ne G.nv :=
  ⟨fun v=>G.kinds.getD v 0,fun e=>G.powers.getD e 0,
   fun e=>⟨G.lhs.getD e.val 0,valid_left G hG e⟩,
   fun e=>⟨G.rhs.getD e.val 0,valid_right G hG e⟩⟩
def relabelCheck (G H : GraphCode) (ep vp : PermCode) : Bool :=
  graphValid G && graphValid H && decide (G.ne=H.ne) && decide (G.nv=H.nv) &&
    decide (ep.Perm (List.range G.ne)) && decide (vp.Perm (List.range G.nv)) &&
    (List.range H.nv).all (fun i=>decide (H.kinds.getD i 0=G.kinds.getD (vp.getD i 0) 0)) &&
    (List.range H.ne).all (fun i=>
      let r:=ep.getD i 0
      let u:=vp.getD (H.lhs.getD i 0) 0
      let v:=vp.getD (H.rhs.getD i 0) 0
      decide (H.powers.getD i 0=G.powers.getD r 0) &&
      decide ((u=G.lhs.getD r 0 ∧ v=G.rhs.getD r 0) ∨
        (u=G.rhs.getD r 0 ∧ v=G.lhs.getD r 0)))
theorem relabelCheck_sound (G H : GraphCode) (ep vp : PermCode)
    (hG : graphValid G=true) (hH : graphValid H=true)
    (h : relabelCheck G H ep vp=true)
    (l : Ix→ℝ) (c : ℕ→List Ix→ℝ)
    (hc : ∀ r a b,a.Perm b→c r a=c r b) :
    evalGraph (rawTensorGraph (rawOfCode H hH)) l c=
      evalGraph (rawTensorGraph (rawOfCode G hG)) l c := by
  unfold relabelCheck at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  have he : G.ne=H.ne := h.1.1.1.1.1.2
  have hv : G.nv=H.nv := h.1.1.1.1.2
  have hep : ep.Perm (List.range G.ne) := h.1.1.1.2
  have hvp : vp.Perm (List.range G.nv) := h.1.1.2
  obtain ⟨ee0,hee⟩ := rawCode_surjective ep hep
  obtain ⟨ev0,hev⟩ := rawCode_surjective vp hvp
  let ee : Fin H.ne≃Fin G.ne := (finCongr he.symm).trans ee0
  let ev : Fin H.nv≃Fin G.nv := (finCongr hv.symm).trans ev0
  have hee' : ∀ i : Fin H.ne,ep.getD i.val 0=(ee i).val := by
    intro i
    rw [←hee]
    exact rawCode_getD ee0 ((finCongr he.symm) i)
  have hev' : ∀ i : Fin H.nv,vp.getD i.val 0=(ev i).val := by
    intro i
    rw [←hev]
    exact rawCode_getD ev0 ((finCongr hv.symm) i)
  apply raw_graph_relabel _ _ ee ev _ _ _ l c hc
  · intro e
    have hh := (h.2 e.val e.isLt).1
    change H.powers.getD e.val 0=G.powers.getD (ep.getD e.val 0) 0 at hh
    rw [hee' e] at hh
    exact hh
  · intro v
    have hh := h.1.2 v.val v.isLt
    change H.kinds.getD v.val 0=G.kinds.getD (vp.getD v.val 0) 0 at hh
    rw [hev' v] at hh
    exact hh
  · intro e
    have hh := (h.2 e.val e.isLt).2
    rw [hee' e,hev' ⟨H.lhs.getD e.val 0,valid_left H hH e⟩,
      hev' ⟨H.rhs.getD e.val 0,valid_right H hH e⟩] at hh
    rcases hh with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact Or.inl ⟨Fin.ext h1,Fin.ext h2⟩
    · exact Or.inr ⟨Fin.ext h1,Fin.ext h2⟩
end
end ChernFive
