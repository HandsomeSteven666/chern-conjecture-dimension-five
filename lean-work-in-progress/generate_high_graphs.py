"""Generate exact kernel-checkable high graph rows from the original archive.
No graph semantics is delegated to external calculation. The packed format
retains every integer field; Lean proves its decoder inverse, checks the
re-encoded integer and both original predicates.
"""
from pathlib import Path
from zipfile import ZipFile
import gzip,json,hashlib,argparse
p=argparse.ArgumentParser()
p.add_argument('archive',type=Path)
p.add_argument('--start',type=int,default=0)
p.add_argument('--count',type=int,default=1024)
p.add_argument('--mode',choices=['direct','packed'],default='packed')
p.add_argument('--output',type=Path,required=True)
a=p.parse_args()
h=hashlib.sha256()
with a.archive.open('rb')as f:
 for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
assert h.hexdigest()=='b1de553d8be0c085ce3bd5de889ca80665b5084fd7bd45155dfcb85530903543'
with ZipFile(a.archive)as z: rows=json.load(gzip.GzipFile(fileobj=z.open('supplement/integers/graphs.json.gz')))
assert len(rows)==108337
def pack(g):
 t,v,E=g
 ds=[len(t),len(v),len(E)]+t+v+[x for e in E for x in e]
 assert len(ds)<100 and all(type(x)is int and 0<=x<64 for x in ds)
 k=1
 for x in reversed(ds):k=x+64*k
 r=k;out=[]
 while r!=1:out.append(r%64);r//=64
 assert out==ds
 T,V,N=out[:3];out=out[3:]
 assert out[:T]==t and out[T:T+V]==v and [out[T+V+3*i:T+V+3*i+3]for i in range(N)]==E
 return k
def lean_graph(g):
 t,v,E=g
 return '⟨'+str(t)+','+str(v)+',['+','.join(str(tuple(e))for e in E)+']⟩'
r=rows[a.start:a.start+a.count];parts=[]
if a.mode=='packed':parts.append('import PackedHighGraphKernel')
else:parts.append('import HighGraphSign')
parts+=['namespace ChernFive','set_option maxRecDepth 100000','set_option maxHeartbeats 0']
for j in range(0,len(r),16):
 name=('p' if a.mode=='packed' else 'g')+str(a.start+j)
 G=r[j:j+16]
 if a.mode=='packed':
  parts.append(f'def {name} : List Nat := {[pack(g)for g in G]}')
  parts.append(f'theorem {name}_ok : {name}.all packedHighGraphCheck=true := by rfl')
 else:
  parts.append(f'def {name} : List HighGraphRow := ['+','.join(lean_graph(g)for g in G)+']')
  parts.append(f'theorem {name}_ok : {name}.all (fun g=>highGraphCheck g && highRowSignEven g)=true := by rfl')
 parts.append(f'#print axioms {name}_ok')
parts.append('end ChernFive')
a.output.write_text('\n'.join(parts)+'\n')
print(a.mode,len(r),a.output.stat().st_size,hashlib.sha256(a.output.read_bytes()).hexdigest())
