from pathlib import Path
import concurrent.futures as cf, subprocess as sp, os, re, hashlib, time, json
base=Path('/mnt/q248')
os.environ['PATH']=str(base/'lean-4.36.0-linux/bin')+':'+os.environ['PATH']
os.environ['LEAN_PATH']='.:'+':'.join(map(str,(base/'codespace/.lake/packages').glob('*/.lake/build/lib/lean')))+':'+os.environ.get('IDEAL_EXTRA','')
files={f.stem:f for f in Path('.').glob('*.lean')}
allowed=set(Path('reduced-'+os.environ['TARGET']+'-project.txt').read_text().splitlines())
files={n:f for n,f in files.items() if n in allowed}
deps={n:re.findall(r'^import +(\S+)',f.read_text(),re.M) for n,f in files.items()}
done={'Mathlib':'436'}
if os.environ.get('IDEAL_EXTRA'):
 for li in deps.values():
  for n in li:
   if n not in files and any((Path(d)/(n.replace('.','/')+'.olean')).exists() for d in os.environ['IDEAL_EXTRA'].split(':')):done[n]='436'
def build(n):
 f=files[n]; key=hashlib.sha256(f.read_bytes()+str([done[d] for d in deps[n]]).encode()).hexdigest()
 k=Path(n+'.hash')
 if k.exists() and k.read_text()==key and Path(n+'.olean').exists():return n,key
 t=time.time()
 with open(n+'.log','w') as out:
  r=sp.run(['lean','-j2','-s65536','-o',n+'.olean',f.name],stdout=out,stderr=sp.STDOUT)
 print(n,r.returncode,round(time.time()-t,1),flush=True)
 if r.returncode==0:k.write_text(key);return n,key
 return n,None
with cf.ThreadPoolExecutor(int(os.getenv("IDEAL_J","10"))) as pool:
 while True:
  ready=[n for n in deps if n not in done and all(done.get(d) for d in deps[n])]
  if not ready:break
  done.update(pool.map(build,ready))
print('OK',sorted(n for n in files if done.get(n)))
print('FAIL',sorted(n for n in files if n in done and not done[n]))
print('WAIT',sorted(n for n in files if n not in done))

