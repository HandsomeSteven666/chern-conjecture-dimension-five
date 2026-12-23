import MixedRadixKernel
import SparseIntSound
namespace ChernFive
noncomputable section
set_option maxHeartbeats 35000

theorem radixDecode_encode (bs ds : List Nat) (h : radixValid bs ds=true) :
    radixDecode bs (radixEncode bs ds)=ds := by
  induction bs generalizing ds with
  | nil=>cases ds <;> simp_all [radixValid,radixDecode,radixEncode]
  | cons b bs ih=>
    cases ds with
    | nil=>simp [radixValid] at h
    | cons d ds=>
      have hh : d<b ∧ radixValid bs ds=true := by simpa [radixValid] using h
      have hb : 0<b := Nat.zero_lt_of_lt hh.1
      simp only [radixEncode,radixDecode,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hb,
        Nat.mod_eq_of_lt hh.1,Nat.div_eq_of_lt hh.1,zero_add,ih ds hh.2]
theorem radixEncode_inj (bs xs ys : List Nat) (hx : radixValid bs xs=true) (hy : radixValid bs ys=true)
    (he : radixEncode bs xs=radixEncode bs ys) : xs=ys := by
  rw [←radixDecode_encode bs xs hx,←radixDecode_encode bs ys hy,he]
theorem radixEncode_add (bs xs ys : List Nat) (hx : radixValid bs xs=true) (hy : radixValid bs ys=true) :
    radixEncode bs (radixAdd xs ys)=radixEncode bs xs+radixEncode bs ys := by
  induction bs generalizing xs ys with
  | nil=>cases xs <;> cases ys <;> simp_all [radixValid,radixEncode,radixAdd]
  | cons b bs ih=>
    cases xs with
    | nil=>simp [radixValid] at hx
    | cons x xs=>
      cases ys with
      | nil=>simp [radixValid] at hy
      | cons y ys=>
        have hx' : x<b ∧ radixValid bs xs=true := by simpa [radixValid] using hx
        have hy' : y<b ∧ radixValid bs ys=true := by simpa [radixValid] using hy
        simp only [radixEncode,radixAdd,ih xs ys hx'.2 hy'.2,Nat.mul_add]
        omega
theorem radixDecode_sum_key (bs xs ys : List Nat) (hx : radixValid bs xs=true) (hy : radixValid bs ys=true)
    (ha : radixValid bs (radixAdd xs ys)=true) :
    radixDecode bs (radixEncode bs xs+radixEncode bs ys)=radixAdd xs ys := by
  rw [←radixEncode_add bs xs ys hx hy,radixDecode_encode bs _ ha]
theorem intSum_scaled_map (v : ℕ→ℝ) (a : ℕ) (c : ℤ) (ys : List SparseTerm) :
    intSum v (ys.map fun y=>(a+y.1,c*y.2))=(c:ℝ)*intSum (fun j=>v (a+j)) ys := by
  induction ys with
  | nil=>simp [intSum]
  | cons y ys ih=>
    rcases y with ⟨j,b⟩
    change ((c*b:ℤ):ℝ)*v (a+j)+intSum v (ys.map fun y=>(a+y.1,c*y.2))=
      (c:ℝ)*((b:ℝ)*v (a+j)+intSum (fun j=>v (a+j)) ys)
    rw [ih,Int.cast_mul];ring
theorem sparseConvolution_val (v : ℕ→ℝ) (xs ys : List SparseTerm) :
    intSum v (sparseConvolution xs ys)=intSum (fun i=>intSum (fun j=>v (i+j)) ys) xs := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    rcases x with ⟨a,c⟩
    simp only [sparseConvolution,List.flatMap_cons]
    rw [intSum_append,intSum_scaled_map]
    change _+intSum v (sparseConvolution xs ys)=_
    rw [ih];rfl
theorem sparseConvolution_congr (v : ℕ→ℝ) (xs ys xa ya : List SparseTerm)
    (hx : checkIntEqual xs xa=true) (hy : checkIntEqual ys ya=true) :
    intSum v (sparseConvolution xs ys)=intSum v (sparseConvolution xa ya) := by
  rw [sparseConvolution_val,sparseConvolution_val,checkIntEqual_sound _ _ _ hx]
  have h : (fun i=>intSum (fun j=>v (i+j)) ys)=(fun i=>intSum (fun j=>v (i+j)) ya) :=
    funext fun i=>checkIntEqual_sound _ _ _ hy
  rw [h]
def radixTermVal (v : List Nat→ℝ) (x : RadixTerm) : ℝ := (x.2:ℝ)*v x.1
def radixTermSum (v : List Nat→ℝ) (xs : List RadixTerm) : ℝ := (xs.map (radixTermVal v)).sum
def originalRadixProduct (xs ys : List RadixTerm) : List RadixTerm :=
  xs.flatMap (fun x=>ys.map (fun y=>(radixAdd x.1 y.1,x.2*y.2)))
theorem radixProduct_encode_eq (bs : List Nat) (xs ys : List RadixTerm)
    (hx : ∀ x∈xs,radixValid bs x.1=true) (hy : ∀ y∈ys,radixValid bs y.1=true) :
    encodeTerms bs (originalRadixProduct xs ys)=sparseConvolution (encodeTerms bs xs) (encodeTerms bs ys) := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    have ha := hx a (by simp)
    have hxs : ∀ x∈xs,radixValid bs x.1=true := fun x hxmem=>hx x (by simp [hxmem])
    unfold encodeTerms originalRadixProduct sparseConvolution at *
    simp only [List.flatMap_cons,List.map_append,List.map_cons,List.map_map]
    rw [ih hxs]
    simp only [List.map_map]
    congr 1
    apply List.map_congr_left
    intro y hy'
    simp only [Function.comp_apply]
    rw [radixEncode_add bs a.1 y.1 ha (hy y hy')]
theorem encodeTerms_decode_val (bs : List Nat) (v : List Nat→ℝ) (xs : List RadixTerm)
    (hx : ∀ x∈xs,radixValid bs x.1=true) :
    intSum (fun i=>v (radixDecode bs i)) (encodeTerms bs xs)=radixTermSum v xs := by
  unfold intSum encodeTerms radixTermSum
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro x hmem
  simp only [Function.comp_apply,intVal,radixTermVal,radixDecode_encode bs x.1 (hx x hmem)]
theorem sparseRadixProductCheck_sound (bs : List Nat) (xs ys : List RadixTerm)
    (xa ya out : List SparseTerm) (v : List Nat→ℝ)
    (h : sparseRadixProductCheck bs xs ys xa ya out=true) :
    intSum (fun i=>v (radixDecode bs i)) out=radixTermSum v (originalRadixProduct xs ys) := by
  unfold sparseRadixProductCheck radixProductValid at h
  simp only [Bool.and_eq_true,List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hx,hy⟩,hz⟩,ha⟩,hb⟩,hc⟩
  have hv : ∀ z∈originalRadixProduct xs ys,radixValid bs z.1=true := by
    intro z hzmem
    obtain ⟨x,hxmem,hxm⟩ := List.mem_flatMap.mp hzmem
    obtain ⟨y,hymem,he⟩ := List.mem_map.mp hxm
    rw [←he]
    exact hz x hxmem y hymem
  rw [←encodeTerms_decode_val bs v _ hv,radixProduct_encode_eq bs xs ys hx hy,
    sparseConvolution_congr _ _ _ xa ya ha hb]
  exact (checkIntEqual_sound _ _ _ hc).symm
theorem radixLe_trans (x y z : List Nat) (h1 : radixLe x y=true) (h2 : radixLe y z=true) : radixLe x z=true := by
  induction x generalizing y z with
  | nil=>cases y <;> cases z <;> simp_all [radixLe]
  | cons a xs ih=>
    cases y with
    | nil=>simp [radixLe] at h1
    | cons b ys=>
      cases z with
      | nil=>simp [radixLe] at h2
      | cons c zs=>
        have h1' : a≤b ∧ radixLe xs ys=true := by simpa [radixLe] using h1
        have h2' : b≤c ∧ radixLe ys zs=true := by simpa [radixLe] using h2
        exact by simp [radixLe,h1'.1.trans h2'.1,ih ys zs h1'.2 h2'.2]
theorem radixLe_valid (bs x y : List Nat) (h1 : radixLe x y=true) (h2 : radixValid bs y=true) : radixValid bs x=true := by
  induction bs generalizing x y with
  | nil=>cases x <;> cases y <;> simp_all [radixLe,radixValid]
  | cons b bs ih=>
    cases x with
    | nil=>cases y <;> simp_all [radixLe,radixValid]
    | cons a xs=>
      cases y with
      | nil=>simp [radixLe] at h1
      | cons c ys=>
        have h1' : a≤c ∧ radixLe xs ys=true := by simpa [radixLe] using h1
        have h2' : c<b ∧ radixValid bs ys=true := by simpa [radixValid] using h2
        simp [radixValid,h1'.1.trans_lt h2'.1,ih xs ys h1'.2 h2'.2]
theorem radixAdd_le (x y cx cy : List Nat) (hx : radixLe x cx=true) (hy : radixLe y cy=true) :
    radixLe (radixAdd x y) (radixAdd cx cy)=true := by
  induction x generalizing y cx cy with
  | nil=>cases cx <;> simp_all [radixLe,radixAdd]
  | cons a xs ih=>
    cases cx with
    | nil=>simp [radixLe] at hx
    | cons c cs=>
      cases y with
      | nil=>cases cy <;> simp_all [radixLe,radixAdd]
      | cons b ys=>
        cases cy with
        | nil=>simp [radixLe] at hy
        | cons d ds=>
          have hx' : a≤c ∧ radixLe xs cs=true := by simpa [radixLe] using hx
          have hy' : b≤d ∧ radixLe ys ds=true := by simpa [radixLe] using hy
          simp [radixAdd,radixLe,Nat.add_le_add hx'.1 hy'.1,ih ys cs ds hx'.2 hy'.2]
theorem radixProductValidFast_sound (bs cx cy : List Nat) (xs ys : List RadixTerm)
    (h : radixProductValidFast bs cx cy xs ys=true) : radixProductValid bs xs ys=true := by
  unfold radixProductValidFast at h
  simp only [Bool.and_eq_true,List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨hc,hx⟩,hy⟩,hcx⟩,hcy⟩
  unfold radixProductValid
  simp only [Bool.and_eq_true,List.all_eq_true]
  exact ⟨⟨(fun a ha=>radixLe_valid bs a.1 _ (radixLe_trans _ _ _ (hx a ha) hcx) hc),
    (fun b hb=>radixLe_valid bs b.1 _ (radixLe_trans _ _ _ (hy b hb) hcy) hc)⟩,
    (fun a ha b hb=>radixLe_valid bs _ _ (radixAdd_le _ _ _ _ (hx a ha) (hy b hb)) hc)⟩
theorem sparseRadixProductCheckFast_sound (bs cx cy : List Nat) (xs ys : List RadixTerm)
    (xa ya out : List SparseTerm) (v : List Nat→ℝ)
    (h : sparseRadixProductCheckFast bs cx cy xs ys xa ya out=true) :
    intSum (fun i=>v (radixDecode bs i)) out=radixTermSum v (originalRadixProduct xs ys) := by
  unfold sparseRadixProductCheckFast at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hvalid,ha⟩,hb⟩,hc⟩
  apply sparseRadixProductCheck_sound bs xs ys xa ya out v
  simp [sparseRadixProductCheck,radixProductValidFast_sound bs cx cy xs ys hvalid,ha,hb,hc]
#print axioms sparseRadixProductCheckFast_sound
#print axioms radixDecode_sum_key
#print axioms sparseRadixProductCheck_sound
end
end ChernFive
