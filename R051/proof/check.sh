set -eu
base=$PWD
ulimit -s 262144
ulimit -Sn 65536
export PATH="/mnt/q248/lean-4.36.0-linux/bin:$PATH"
ML=$(printf '%s:' /mnt/q248/codespace/.lake/packages/*/.lake/build/lib/lean)
export LEAN_PATH="$PWD:$PWD/cb:$PWD/cb/lean:$PWD/cb/ThirdParty:$ML$PWD/deps/Migrated/ternary-goldbach/elliotglazer/.lake/build/lib/lean:$PWD/deps/.lake/build/lib/lean:$PWD/deps/Migrated/Visio-Vanitas/buchstab-switching/k2/.lake/build/lib/lean"
mkdir -p replay
date -u
python3 - <<'PY'
from pathlib import Path
import subprocess, concurrent.futures as ft, time, hashlib
def check(f):
 n=f.stem
 log=Path('replay',n+'.txt')
 h=Path('replay',n+'.ok')
 k=hashlib.sha256(f.read_bytes()).hexdigest()
 if h.exists() and h.read_text()==k:return
 t=time.time()
 with log.open('w') as out:
  r=subprocess.run(['leanchecker','-v',n],stdout=out,stderr=subprocess.STDOUT)
 if r.returncode==0:h.write_text(k)
 print(n,r.returncode,round(time.time()-t,2),flush=True)
with ft.ThreadPoolExecutor(6) as pool:list(pool.map(check,sorted(Path('.').glob('*.olean'))))
PY
date -u
