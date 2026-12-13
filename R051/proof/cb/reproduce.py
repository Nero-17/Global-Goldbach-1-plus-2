import re,sys,os,time,subprocess as sp,concurrent.futures as cf,graphlib,pathlib as pl
start=time.monotonic()
root=pl.Path.cwd()
import hashlib,json,heapq,csv
manifest=json.loads((root/'SOURCES.json').read_text())['modules']
deps={}
locations={}
logs=root/'timing'
logs.mkdir(exist_ok=True)
def visit(name):
 if name in deps: return
 for folder in (root,root/'lean',root/'ThirdParty'):
  f=folder/(name.replace('.','/')+'.lean')
  if f.is_file():break
 else:
  if name.startswith(('Mathlib','Lean','Std','Init','Batteries','Qq','Aesop','ImportGraph','ProofWidgets','Plausible','PublicReduction','KHigh','GRHCompact')):return
  print('external',name,flush=True)
  return
 if folder!=root:
  m=manifest[name]
  if (root/m['path'])!=f or hashlib.sha256(f.read_bytes()).hexdigest()!=m['sha256']:raise ValueError('checksum '+name)
 deps[name]=[]
 locations[name]=folder,f
 for d in re.findall(r'^\s*(?:(?:public|private|meta|all)\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.]+)',f.read_text(),re.M):
  visit(d)
  if d in deps:deps[name].append(d)
for n in sys.argv[1:]:visit(n)
for n in pl.Path(os.environ['INPUTS']).read_text().splitlines():visit(n)
print('modules',len(deps),flush=True)
def go(n):
 folder,f=locations[n]
 out=f.with_suffix('.olean')
 if out.is_file() and out.stat().st_mtime>=max([f.stat().st_mtime]+[locations[d][1].with_suffix('.olean').stat().st_mtime for d in deps[n]]):return True
 t=time.monotonic()
 with (logs/(n+'.log')).open('w') as log:
  res=sp.run(['lean','-j1','-s65536','-o',str(out.relative_to(folder)),str(f.relative_to(folder))],cwd=folder,stdout=log,stderr=sp.STDOUT)
 print(f'{time.monotonic()-start:.2f} {n} {res.returncode} {time.monotonic()-t:.2f}',flush=True)
 return res.returncode==0
raw={r['module']:float(r['seconds']) for r in csv.DictReader(open('stage_times.csv'))}
q=[n for n in deps if n in manifest]
print('upstream',len(q),'seconds',sum(raw[n] for n in q),flush=True)
if 'GoldbachDistinct' in deps:
 assert len(q)==33871
if os.environ.get('GRAPH_ONLY')=='1':sys.exit(0)
nexts={n:[] for n in deps}
for n,ds in deps.items():
 for d in ds:nexts[d].append(n)
rank={}
for n in reversed(list(graphlib.TopologicalSorter(deps).static_order())):
 rank[n]=raw.get(n,6.)+max([rank[j] for j in nexts[n]]+[0.])
ts=graphlib.TopologicalSorter(deps)
ts.prepare()
jobs=int(os.getenv('J','16'))
assert 1<=jobs<=56
running={}
queue=[]
bad=[]
with cf.ThreadPoolExecutor(max_workers=jobs) as ex:
 while ts.is_active():
  for n in ts.get_ready():heapq.heappush(queue,(-rank[n],n))
  while queue and len(running)<jobs and not bad:
   n=heapq.heappop(queue)[1]
   running[ex.submit(go,n)]=n
  if not running:break
  for r in cf.wait(running,return_when=cf.FIRST_COMPLETED)[0]:
   n=running.pop(r)
   if r.result():ts.done(n)
   else:bad.append(n)
print('END',time.monotonic()-start,'errors',bad)
sys.exit(bool(bad))
