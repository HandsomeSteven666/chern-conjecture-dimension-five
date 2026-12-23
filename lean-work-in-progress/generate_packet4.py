"""Reconstruct the exact representative packet-4 certificate from the
original Chern5 reproducibility archive. No third-party executable is
loaded. The generated Lean checks must be replayed after all dependencies
are restored. Usage: python generate_packet4.py Chern5_reproducibility.zip
"""
from pathlib import Path
from zipfile import ZipFile
from collections import defaultdict
import json,gzip,hashlib,sys
zpath=Path(sys.argv[1])
EXPECTED='b1de553d8be0c085ce3bd5de889ca80665b5084fd7bd45155dfcb85530903543'
h=hashlib.sha256()
with zpath.open('rb') as f:
 for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
assert h.hexdigest()==EXPECTED,'original source SHA mismatch'
def readblock(z,u):
 with gzip.GzipFile(fileobj=z.open('supplement/integers/base.json.gz')) as f:
  depth=0;bindex=-1;keep=False;data=bytearray()
  for chunk in iter(lambda:f.read(65536),b''):
   for a in chunk:
    if keep:data.append(a)
    if a==91:
     if depth==2 and not keep:
      bindex+=1
      if bindex==u:keep=True;data.append(a)
     depth+=1
    elif a==93:
     depth-=1
     if keep and depth==2:return json.loads(data)
 raise ValueError('base block missing')
with ZipFile(zpath) as z:
 catalog=json.load(gzip.GzipFile(fileobj=z.open('supplement/integers/catalog.json.gz')))
 signature,rank,j,P,projection=catalog[4]
 T=readblock(z,4)
assert rank==3 and len(T)==len(P) and all(len(r)==1 for r in T)
ordinals=[1,4,5,6,7,8,9,16,17,18,19,20,21,22,23,24,25,26,27,33,34,35,40,44,45,46,47,48,49,50,51,52,53,54,55,60,61,62,63,64,65,66,67,68,73,78,79,80,81,82,83,89,90,91]
assert next(c for p,c in projection if p==[2,1,0])==1
def transform(g):
 f,k,E=g
 def perm(a):return -(1+[2,1,0][-a-1]) if a<0 else a
 return f,k,sorted((min(perm(a),perm(b)),max(perm(a),perm(b)),p)for a,b,p in E)
L=[P[i]for i in ordinals];R=[transform(P[i])for i in ordinals]
assert all(k==[3] and [tuple(e[:2])for e in E]==[(-3,-2),(-1,0),(0,0)]for f,k,E in L)
assert all(k==[3] and [tuple(e[:2])for e in E]==[(-3,0),(-2,-1),(0,0)]for f,k,E in R)
C=[T[i][0]for i in ordinals]
assert len(L)==len(R)==len(C)==54
def key(g,left):
 f,k,E=g
 p=[e[2]for e in E]
 return [f.count(i)for i in (3,4,5)]+([p[2],0,p[0]+p[1]] if left else [0,p[2],p[0]+p[1]])
x=[key(g,True)for g in L];y=[key(g,False)for g in R]
bx=[max(v[j]for v in x)for j in range(6)];by=[max(v[j]for v in y)for j in range(6)]
bases=[a+b+1 for a,b in zip(bx,by)]
assert bases==[5,3,3,5,5,13]
def encode(bs,v):
 z=0
 for b,a in reversed(list(zip(bs,v))):
  assert 0<=a<b
  z=a+b*z
 return z
def clean(d):return sorted((k,v)for k,v in d.items()if v)
A=defaultdict(int);B=defaultdict(int);S=defaultdict(int);canon=defaultdict(int)
for v,c in zip(x,C):A[encode(bases,v)]+=c
for v,c in zip(y,C):B[encode(bases,v)]+=c
for i,a in A.items():
 for j,b in B.items():S[i+j]+=a*b
# Direct source-pair expansion, using the exact closed two-loop topology
# rather than the previously aggregated exponent-key array.
for a,g in zip(C,L):
 for b,h in zip(C,R):
  ft=g[0]+h[0]
  l=g[2][2][2];r=h[2][2][2]
  cross=sum(e[2]for e in g[2][:2])+sum(e[2]for e in h[2][:2])
  ds=[ft.count(i)for i in (3,4,5)]+[min(l,r),cross,max(l,r)]
  canon[encode([5,3,3,5,13,5],ds)]+=a*b
assert len(clean(A))==len(clean(B))==22 and len(clean(S))==253 and len(clean(canon))==167
def lean(x):
 if isinstance(x,int):return str(x) if x>=0 else '('+str(x)+')'
 if isinstance(x,tuple):return '('+','.join(map(lean,x))+')'
 if isinstance(x,list):return '['+','.join(map(lean,x))+']'
 raise TypeError(x)
text='import MixedRadixKernel\nnamespace ChernFive.GramRadixPacket4\n'
for n,(d,t) in {'bases':(bases,'List Nat'),'capX':(bx,'List Nat'),'capY':(by,'List Nat'),
 'origX':(list(zip(x,C)),'List RadixTerm'),'origY':(list(zip(y,C)),'List RadixTerm'),
 'aggX':(clean(A),'List SparseTerm'),'aggY':(clean(B),'List SparseTerm'),'result':(clean(S),'List SparseTerm')}.items():text+=f'def {n} : {t} := {lean(d)}\n'
text+='end ChernFive.GramRadixPacket4\n'
Path('GramRadixPacket4Data.lean').write_text(text)
Path('GramRadixPacket4Fast.lean').write_text('''import GramRadixPacket4Data
namespace ChernFive.GramRadixPacket4
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checkedFast : sparseRadixProductCheckFast bases capX capY origX origY aggX aggY result=true := by rfl
#print axioms checkedFast
end ChernFive.GramRadixPacket4
''')
Path('GramPacket4CanonicalData.lean').write_text('import GramRadixPacket4Data\nnamespace ChernFive.GramRadixPacket4\ndef canonicalBases : List Nat := [5,3,3,5,13,5]\ndef sourceCanonicalResult : List SparseTerm := '+lean(clean(canon))+'\nend ChernFive.GramRadixPacket4\n')
def entry(i,g):
 f,v,E=g
 return (i,list(f),list(v),[tuple(e)for e in E],T[i][0])
s='''import GramRadixPacket4TopologyWitness
namespace ChernFive.GramRadixPacket4TopologyWitness
open ChernFive.GramRadixPacket4
set_option maxRecDepth 10000
set_option maxHeartbeats 0
abbrev SourceRow := Nat × List Nat × List Nat × List (Int×Int×Nat) × Int
def sourceOrdinal (r : SourceRow) : Nat := r.1
def sourceTrace (r : SourceRow) : List Nat := r.2.1
def sourceKinds (r : SourceRow) : List Nat := r.2.2.1
def sourceEdges (r : SourceRow) : List (Int×Int×Nat) := r.2.2.2.1
def sourceCoeff (r : SourceRow) : Int := r.2.2.2.2
'''
for nm,d in [('sourceRowsL',[entry(i,P[i])for i in ordinals]),('sourceRowsR0',[entry(i,P[i])for i in ordinals]),('sourceRowsR',[entry(i,transform(P[i]))for i in ordinals])]:
 s+=f'def {nm} : List SourceRow := {lean(d)}\n'
s+='''def endpointCode (owner : Fin 3→Fin 1) : (Fin 3⊕Fin 3)→Int
  | .inl i => Int.ofNat (owner i).val
  | .inr i => -1-Int.ofNat i.val
def topologyCode (W : OpenEinsteinWord (Fin 3) (Fin 3) (Fin 3) (Fin 1)) (owner : Fin 3→Fin 1) :
    List (Int×Int) := List.ofFn fun e=>(endpointCode owner (W.left e),endpointCode owner (W.right e))
def sourceTopology (r : SourceRow) : List (Int×Int) := (sourceEdges r).map fun e=>(e.1,e.2.1)
def sourcePowers (r : SourceRow) : List Nat := (sourceEdges r).map fun e=>e.2.2
theorem sourceLeftTopo : sourceRowsL.all (fun r=>decide (sourceKinds r=List.ofFn A.kind ∧ sourceTopology r=topologyCode A AOwner))=true := by rfl
theorem sourceRightTopo : sourceRowsR.all (fun r=>decide (sourceKinds r=List.ofFn B.kind ∧ sourceTopology r=topologyCode B BOwner))=true := by rfl
theorem sourceLeftTrace : sourceRowsL.map sourceTrace=sourceTraceL := by rfl
theorem sourceRightTrace : sourceRowsR.map sourceTrace=sourceTraceR := by rfl
theorem sourceLeftPower : sourceRowsL.map sourcePowers=sourcePowerL := by rfl
theorem sourceRightPower : sourceRowsR.map sourcePowers=sourcePowerR := by rfl
theorem sourceLeftCoeff : sourceRowsL.map sourceCoeff=origX.map Prod.snd := by rfl
theorem sourceRightCoeff : sourceRowsR.map sourceCoeff=origY.map Prod.snd := by rfl
def permEndpoint (a : Int) : Int := if a= -1 then -3 else if a= -3 then -1 else a
def permEdge (e : Int×Int×Nat) : Int×Int×Nat :=
  let a := permEndpoint e.1; let b := permEndpoint e.2.1
  (min a b,max a b,e.2.2)
def sourceProjectionCheck (r s : SourceRow) : Bool :=
  decide (sourceOrdinal r=sourceOrdinal s ∧ sourceTrace r=sourceTrace s ∧ sourceKinds r=sourceKinds s ∧
    sourceCoeff r=sourceCoeff s ∧ List.Perm ((sourceEdges r).map permEdge) (sourceEdges s))
theorem sourceProjection : (sourceRowsR0.zip sourceRowsR).all (fun a=>sourceProjectionCheck a.1 a.2)=true := by rfl
#print axioms sourceLeftTopo
#print axioms sourceRightTopo
#print axioms sourceLeftCoeff
#print axioms sourceRightCoeff
#print axioms sourceProjection
end ChernFive.GramRadixPacket4TopologyWitness
'''
Path('GramPacket4SourceRows.lean').write_text(s)
# The fixed topology witness below is the reconstructed proof for this
# particular group; the lists of powers and traces are extracted anew.
s='''import TopologyPathWitness
import GramRadixPacket4Data
namespace ChernFive.GramRadixPacket4TopologyWitness
open ChernFive.GramRadixPacket4
open scoped BigOperators
set_option maxRecDepth 3500
set_option maxHeartbeats 50000
def A : OpenEinsteinWord (Fin 3) (Fin 3) (Fin 3) (Fin 1) :=
  ⟨(fun e=>#[Sum.inr (2:Fin 3),Sum.inr (0:Fin 3),Sum.inl (1:Fin 3)][e.val]!),
    (fun e=>#[Sum.inr (1:Fin 3),Sum.inl (0:Fin 3),Sum.inl (2:Fin 3)][e.val]!),fun _=>0,
    (fun v=>#[3][v.val]!), (fun v=>#[[Sum.inl (0:Fin 3),Sum.inl (1:Fin 3),Sum.inl (2:Fin 3)]][v.val]!)⟩
def AOwner (i : Fin 3) : Fin 1 := #[(0:Fin 1),(0:Fin 1),(0:Fin 1)][i.val]!
def B : OpenEinsteinWord (Fin 3) (Fin 3) (Fin 3) (Fin 1) :=
  ⟨(fun e=>#[Sum.inr (2:Fin 3),Sum.inr (1:Fin 3),Sum.inl (1:Fin 3)][e.val]!),
    (fun e=>#[Sum.inl (0:Fin 3),Sum.inr (0:Fin 3),Sum.inl (2:Fin 3)][e.val]!),fun _=>0,
    (fun v=>#[3][v.val]!), (fun v=>#[[Sum.inl (0:Fin 3),Sum.inl (1:Fin 3),Sum.inl (2:Fin 3)]][v.val]!)⟩
def BOwner (i : Fin 3) : Fin 1 := #[(0:Fin 1),(0:Fin 1),(0:Fin 1)][i.val]!
abbrev Label := (Fin 3⊕Fin 3)⊕Fin 3
abbrev Atom := Fin 3⊕Fin 3
def φ (a : Label) : Fin 3 := match a with
  | Sum.inl (Sum.inl i)=>#[(2:Fin 3),(0:Fin 3),(0:Fin 3)][i.val]!
  | Sum.inl (Sum.inr i)=>#[(2:Fin 3),(1:Fin 3),(1:Fin 3)][i.val]!
  | Sum.inr i=>#[(2:Fin 3),(2:Fin 3),(2:Fin 3)][i.val]!
def rep (j : Fin 3) : Label := #[Sum.inl (Sum.inl (1:Fin 3)),Sum.inl (Sum.inr (1:Fin 3)),Sum.inl (Sum.inl (0:Fin 3))][j.val]!
def paths (a : Label) : List Atom := match a with
  | Sum.inl (Sum.inl i)=>#[[],[],[Sum.inl (2:Fin 3)]][i.val]!
  | Sum.inl (Sum.inr i)=>#[[Sum.inr (0:Fin 3),Sum.inl (0:Fin 3),Sum.inr (1:Fin 3),Sum.inl (1:Fin 3)],[],[Sum.inr (2:Fin 3)]][i.val]!
  | Sum.inr i=>#[[Sum.inl (1:Fin 3)],[Sum.inr (1:Fin 3),Sum.inl (1:Fin 3)],[Sum.inl (0:Fin 3),Sum.inr (1:Fin 3),Sum.inl (1:Fin 3)]][i.val]!
theorem hrep : ∀ j,φ (rep j)=j := by intro j;fin_cases j <;> rfl
theorem hedge : ∀ e,φ ((joinOpenWords A B).left e)=φ ((joinOpenWords A B).right e) := by rintro (i|i) <;> fin_cases i <;> rfl
theorem hpaths : ∀ a,followTopology (joinOpenWords A B) a (paths a)=some (rep (φ a)) := by rintro ((i|i)|i) <;> fin_cases i <;> rfl
theorem actualTopologyPaths : ∀ a,Relation.EqvGen (edgeConstraint (joinOpenWords A B)) a (rep (φ a)) := topologyPathTable_sound _ _ _ _ hpaths
def leftMapped (e : Fin 3) : Fin 3 := φ (joinOpenLeft (A.left e))
def rightMapped (e : Fin 3) : Fin 3 := φ (joinOpenRight (B.left e))
theorem leftMapped_exact : ∀ e,leftMapped e=#[(2:Fin 3),(2:Fin 3),(0:Fin 3)][e.val]! := by intro e;fin_cases e <;> rfl
theorem rightMapped_exact : ∀ e,rightMapped e=#[(2:Fin 3),(2:Fin 3),(1:Fin 3)][e.val]! := by intro e;fin_cases e <;> rfl
def traceDegrees : List Nat := [3,4,5]
'''
for side,arr,which,target in [('L',L,'leftMapped','origX'),('R',R,'rightMapped','origY')]:
 s+=f"def sourceTrace{side} : List (List Nat) := {lean([g[0]for g in arr])}\n"
 s+=f"def sourcePower{side} : List (List Nat) := {lean([[e[2]for e in g[2]]for g in arr])}\n"
 s+=f'''def calc{side} : List (List Nat) := (sourceTrace{side}.zip sourcePower{side}).map (fun a=>
  (traceDegrees.map fun t=>a.1.count t)++mappedPowerList {which} (fun e : Fin 3=>a.2.getD e.val 0))
theorem sourceMap{side} : calc{side}=({target}.map Prod.fst) := by rfl
'''
s+='''theorem allPowerPairs (p : Fin 3→Nat) (q : Fin 3→Nat) (l : Ix→ℝ) (c : Nat→List Ix→ℝ) :
    (∑ z,openEinsteinEval (openWordWithPower A p) l c z*openEinsteinEval (openWordWithPower B q) l c z)=
      evalGraph ⟨fun j=>leftComponentPower A φ p j+rightComponentPower B φ q j,
        (joinOpenWords A B).kind,fun v=>((joinOpenWords A B).slots v).map φ⟩ l c :=
  topologyPair_factorization A B p q φ rep hrep hedge actualTopologyPaths l c
#print axioms actualTopologyPaths
#print axioms sourceMapL
#print axioms sourceMapR
#print axioms allPowerPairs
end ChernFive.GramRadixPacket4TopologyWitness
'''
Path('GramRadixPacket4TopologyWitness.lean').write_text(s)
print('Recovered packet4: 54×54 original pairs, 22×22 unique keys, 253 sparse terms, 167 canonical terms.')
