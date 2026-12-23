import PackedHighGraphKernel
namespace ChernFive
set_option maxHeartbeats 60000
theorem packGraphDigits_pos (xs : List Nat) : 0<packGraphDigits xs := by
  induction xs with
  | nil=>decide
  | cons a xs ih=>simp [packGraphDigits];omega
theorem unpackGraphDigits_pack (xs : List Nat) (h : ∀ a∈xs,a<64) (n : Nat) (hn : xs.length+1≤n) :
    unpackGraphDigits n (packGraphDigits xs)=xs := by
  induction xs generalizing n with
  | nil=>cases n <;> simp_all [packGraphDigits,unpackGraphDigits]
  | cons a xs ih=>
    cases n with
    | zero=>simp at hn
    | succ n=>
      have ha:=h a (by simp)
      have hxs : ∀ x∈xs,x<64 := fun x hx=>h x (by simp [hx])
      have hap : 0<packGraphDigits xs := packGraphDigits_pos xs
      have hk : a+64*packGraphDigits xs≠1 := by omega
      have hn' : xs.length+1≤n := by simp at hn;omega
      simp only [packGraphDigits,unpackGraphDigits,hk,if_false,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,
        Nat.add_mul_div_left _ _ (by decide : 0<64),Nat.div_eq_of_lt ha,Nat.zero_add,ih hxs n hn']
theorem digitsEdges_edgeDigits (es : List (Nat×Nat×Nat)) : digitsEdges (edgeDigits es)=es := by
  induction es with
  | nil=>rfl
  | cons e es ih=>rcases e with ⟨a,b,p⟩;simp [edgeDigits,digitsEdges,ih]
theorem edgeDigits_length (es : List (Nat×Nat×Nat)) : (edgeDigits es).length=3*es.length := by
  induction es with
  | nil=>rfl
  | cons e es ih=>rcases e with ⟨a,b,p⟩;simp [edgeDigits,ih];omega
theorem highRowFromDigits_inverse (g : HighGraphRow) : highRowFromDigits (highRowDigits g)=g := by
  rcases g with ⟨t,v,e⟩
  change HighGraphRow.mk ((t++v++edgeDigits e).take t.length)
    (((t++v++edgeDigits e).drop t.length).take v.length)
    (digitsEdges (((t++v++edgeDigits e).drop (t.length+v.length)).take (3*e.length))) =
      HighGraphRow.mk t v e
  simp only [List.append_assoc,List.take_left,List.drop_left,List.drop_append,
    ←edgeDigits_length,List.take_length,digitsEdges_edgeDigits]
theorem highRowUnpack_pack (g : HighGraphRow) (hd : ∀ a∈highRowDigits g,a<64)
    (hN : (highRowDigits g).length+1≤100) : highRowUnpack (highRowPack g)=g := by
  unfold highRowUnpack highRowPack
  rw [unpackGraphDigits_pack _ hd _ hN,highRowFromDigits_inverse]
theorem packedHighGraphCheck_sound (code : Nat) (h : packedHighGraphCheck code=true) :
    highRowPack (highRowUnpack code)=code ∧
      highGraphCheck (highRowUnpack code)=true ∧ highRowSignEven (highRowUnpack code)=true := by
  unfold packedHighGraphCheck at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  tauto
#print axioms highRowUnpack_pack
#print axioms packedHighGraphCheck_sound
end ChernFive
