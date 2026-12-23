import Mathlib.Data.List.Nodup
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.EquivFin
namespace ChernFive
noncomputable section
abbrev PermCode := List ℕ
def rawCode {n:ℕ} (e : Fin n≃Fin n) : PermCode := List.ofFn (fun i=>(e i).val)
theorem rawCode_getD {n:ℕ} (e : Fin n≃Fin n) (i : Fin n) : (rawCode e).getD i.val 0=(e i).val := by
  unfold rawCode
  have h:i.val<(List.ofFn fun j=>(e j).val).length:=by simp
  rw [List.getD,List.getElem?_eq_getElem h,Option.getD_some,List.getElem_ofFn]
theorem rawCode_surjective {n:ℕ} (p : PermCode) (hp : p.Perm (List.range n)) : ∃ e : Fin n≃Fin n,rawCode e=p := by
  have hn : p.length=n := hp.length_eq.trans List.length_range
  have hN : p.Nodup := hp.nodup_iff.mpr List.nodup_range
  have hlt (i : Fin n) : p.getD i.val 0<n := by
    have hi : i.val<p.length := hn ▸ i.isLt
    rw [List.getD,List.getElem?_eq_getElem hi,Option.getD_some]
    exact List.mem_range.mp (hp.mem_iff.mp (List.getElem_mem hi))
  let f : Fin n→Fin n := fun i=>⟨p.getD i.val 0,hlt i⟩
  have hf : Function.Injective f := by
    intro i j h
    have h' := congrArg Fin.val h
    have hi : i.val<p.length := hn ▸ i.isLt
    have hj : j.val<p.length := hn ▸ j.isLt
    simp only [f,List.getD,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some] at h'
    exact Fin.ext ((List.Nodup.getElem_inj_iff hN).mp h')
  let e : Fin n≃Fin n := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf,rfl⟩)
  refine ⟨e,?_⟩
  apply List.ext_get
  · simp [rawCode,hn]
  · intro i hi hj
    simp [rawCode,List.getElem_ofFn,e,f,List.getD,List.getElem?_eq_getElem hj]
#print axioms rawCode_surjective
end
end ChernFive
