import HighGraphSign
namespace ChernFive
def packGraphDigits : List Nat→Nat
  | []=>1
  | a::as=>a+64*packGraphDigits as
def unpackGraphDigits : Nat→Nat→List Nat
  | 0,_=>[]
  | n+1,k=>if k=1 then [] else (k%64)::unpackGraphDigits n (k/64)
def edgeDigits : List (Nat×Nat×Nat)→List Nat
  | []=>[]
  | (a,b,p)::es=>a::b::p::edgeDigits es
def digitsEdges : List Nat→List (Nat×Nat×Nat)
  | a::b::p::es=>(a,b,p)::digitsEdges es
  | _=>[]
def highRowDigits (g : HighGraphRow) : List Nat :=
  g.traces.length::g.kinds.length::g.edges.length::(g.traces++g.kinds++edgeDigits g.edges)
def highRowPack (g : HighGraphRow) : Nat := packGraphDigits (highRowDigits g)
def highRowFromDigits : List Nat→HighGraphRow
  | t::v::e::xs=>⟨xs.take t,(xs.drop t).take v,digitsEdges ((xs.drop (t+v)).take (3*e))⟩
  | _=>⟨[],[],[]⟩
def highRowUnpack (code : Nat) : HighGraphRow := highRowFromDigits (unpackGraphDigits 100 code)
def packedHighGraphCheck (code : Nat) : Bool :=
  let g:=highRowUnpack code
  decide (highRowPack g=code) && highGraphCheck g && highRowSignEven g
end ChernFive
