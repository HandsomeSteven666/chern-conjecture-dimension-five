import SparseIntKernel
namespace ChernFive
def radixEncode : List Nat→List Nat→Nat
  | b::bs,d::ds=>d+b*radixEncode bs ds
  | _,_=>0
def radixDecode : List Nat→Nat→List Nat
  | [],_=>[]
  | b::bs,k=>(k%b)::radixDecode bs (k/b)
def radixValid : List Nat→List Nat→Bool
  | [],[]=>true
  | b::bs,d::ds=>decide (d<b) && radixValid bs ds
  | _,_=>false
def radixAdd : List Nat→List Nat→List Nat
  | a::as,b::bs=>(a+b)::radixAdd as bs
  | _,_=>[]
abbrev RadixTerm := List Nat × Int
abbrev SparseTerm := Nat × Int
def encodeTerms (bases : List Nat) (xs : List RadixTerm) : List SparseTerm :=
  xs.map (fun x=>(radixEncode bases x.1,x.2))
def sparseConvolution (xs ys : List SparseTerm) : List SparseTerm :=
  xs.flatMap (fun x=>ys.map (fun y=>(x.1+y.1,x.2*y.2)))
def radixProductValid (bases : List Nat) (xs ys : List RadixTerm) : Bool :=
  xs.all (fun x=>radixValid bases x.1) && ys.all (fun y=>radixValid bases y.1) &&
  xs.all (fun x=>ys.all (fun y=>radixValid bases (radixAdd x.1 y.1)))
def sparseRadixProductCheck (bases : List Nat) (xs ys : List RadixTerm)
    (xagg yagg result : List SparseTerm) : Bool :=
  radixProductValid bases xs ys && checkIntEqual (encodeTerms bases xs) xagg &&
    checkIntEqual (encodeTerms bases ys) yagg && checkIntEqual (sparseConvolution xagg yagg) result
def radixLe : List Nat→List Nat→Bool
  | d::ds,c::cs=>decide (d≤c) && radixLe ds cs
  | [],[]=>true
  | _,_=>false
def radixProductValidFast (bs cx cy : List Nat) (xs ys : List RadixTerm) : Bool :=
  radixValid bs (radixAdd cx cy) && xs.all (fun x=>radixLe x.1 cx) && ys.all (fun y=>radixLe y.1 cy) &&
  radixLe cx (radixAdd cx cy) && radixLe cy (radixAdd cx cy)
def sparseRadixProductCheckFast (bs cx cy : List Nat) (xs ys : List RadixTerm)
    (xa ya out : List SparseTerm) : Bool :=
  radixProductValidFast bs cx cy xs ys && checkIntEqual (encodeTerms bs xs) xa &&
    checkIntEqual (encodeTerms bs ys) ya && checkIntEqual (sparseConvolution xa ya) out
end ChernFive
