import Init.Data.List.Sort.Basic
namespace ChernFive
def scanInt (k : Nat) (a : Int) : List (Nat × Int) → Bool
  | [] => decide (a=0)
  | (j,b)::xs => if k=j then scanInt k (a+b) xs else decide (a=0) && scanInt j b xs
def mergeIntFuel : Nat→List (Nat×Int)→List (Nat×Int)→List (Nat×Int)
  | 0,x,y=>x++y
  | _+1,[],y=>y
  | _+1,x,[]=>x
  | n+1,x::xs,y::ys=>if x.1≤y.1 then x::mergeIntFuel n xs (y::ys) else y::mergeIntFuel n (x::xs) ys
def mergeIntRuns : List (List (Nat×Int))→List (List (Nat×Int))
  | x::y::zs=>mergeIntFuel (x.length+y.length) x y::mergeIntRuns zs
  | xs=>xs
def sortIntRuns : Nat→List (List (Nat×Int))→List (Nat×Int)
  | 0,xs=>xs.flatten
  | _+1,[]=>[]
  | _+1,[x]=>x
  | n+1,x::y::zs=>sortIntRuns n (mergeIntRuns (x::y::zs))
def sortInt (xs : List (Nat×Int)) : List (Nat×Int) :=
  sortIntRuns xs.length (xs.map fun x=>[x])
def checkIntZero (xs : List (Nat × Int)) : Bool :=
  match sortInt xs with
  | [] => true
  | (k,a)::ys => scanInt k a ys
def checkIntEqual (xs ys : List (Nat × Int)) : Bool :=
  checkIntZero (xs ++ ys.map (fun p=>(p.1,-p.2)))
end ChernFive
