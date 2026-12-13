set -eu
cd /mnt/q248/q248_r051_064448
python3 - <<'PY'
from pathlib import Path as P
import hashlib
names=P('runtime-import-base.txt').read_text().splitlines()
assert len(set(names))==len(names)==50
rows=[]
for n in names:
 f=P('/mnt/q248/ideal1213')/(n+'.olean')
 if not f.exists(): f=f.parent/'cb'/f.name
 h=hashlib.sha256(f.read_bytes()).hexdigest()
 assert P('replayBase',n+'.ok').read_text()==h
 log=P('replayBase',n+'.txt').read_text()
 assert 'replaying '+n in log.splitlines() and 'uncaught exception' not in log
 rows.append(n+'\t'+h)
P('base.tsv').write_text('\n'.join(rows)+'\n')
assert len(P('verified.tsv').read_text().splitlines())==13111
print('PASS 50 reused project modules')
PY
cp ../finish51.log ../retry51.log ../finish51.sh ../retry51.sh ~/r051safe/Statements.lean .
tar czf ~/r051safe/complete.tgz replay replayBase replayDelta statements.log Statements.lean finish51.sh retry51.sh finish51.log retry51.log validate_final.py verified.tsv base.tsv env.sh closure.sha256 runtime-import-*.txt
sha256sum ~/r051safe/complete.tgz
date -u