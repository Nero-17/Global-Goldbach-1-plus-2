#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
target=JPrimes
set -eu
base=$PWD
ulimit -s 262144
ulimit -Sn 65536
export PATH="/mnt/q248/lean-4.36.0-linux/bin:$PATH"
ML=$(printf '%s:' /mnt/q248/codespace/.lake/packages/*/.lake/build/lib/lean)
export LEAN_PATH="$PWD:$PWD/cb:$PWD/cb/lean:$PWD/cb/ThirdParty:$ML$PWD/deps/Migrated/ternary-goldbach/elliotglazer/.lake/build/lib/lean:$PWD/deps/.lake/build/lib/lean:$PWD/deps/Migrated/Visio-Vanitas/buchstab-switching/k2/.lake/build/lib/lean"

test -e /mnt/q248/codespace/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean
lean --version | grep 'version 4.36.0'
if [ ! -f deps/READY ]; then
(
command -v 7za
mkdir -p deps
cd deps
base=https://github.com/CGandGameEngineLearner/goldbach-proofs/releases/download/dep-lib-v1.3
sed 's/\r$//' ../literature_SHA256SUMS > SHA256SUMS
awk '{print $2}' SHA256SUMS | xargs -n1 -P4 sh -c 'curl -fLsS --retry 3 -C - -o "$1" "${0}/$1"' "$base"
sha256sum -c SHA256SUMS
7za x goldbach-work-dep-lib-v1.3-part1.7z.001 'Migrated/Visio-Vanitas/buchstab-switching/k2/.lake/build/lib/lean/*' -y -mmt=8
7za x goldbach-work-dep-lib-v1.3-part2.7z.001 'Migrated/ternary-goldbach/elliotglazer/.lake/build/lib/lean/*' '.lake/build/lib/lean/GRHCompact/*' -y -mmt=8
touch READY

)
fi
(
cd cb
if [ ! -e SOURCES.json ]; then
archive=386c0473.tar.gz
curl -fLsS --retry 3 https://codeload.github.com/change-of-basis-project/prime-plus-p2-grh-4e18/tar.gz/386c0473ece2a12587eaa507856d592db79d7045 -o "$archive"
echo "9974ff9d1de8d3acb1719f063fbab8050219772be702ca9d73150ed53f793ee6  $archive" | sha256sum -c -
tar -xzf "$archive" --strip-components=1 --wildcards '*/lean/*' '*/ThirdParty/*' '*/docs/*' '*/SOURCES.json' '*/LICENSE' '*/NOTICE'

fi
export J=${J:-24}
export INPUTS="../reduced-$target-actual.txt"
python3 reproduce.py BVolume BGapConditional SqCap SqAdapter | tee ../upstream-"$target".log
)
export IDEAL_EXTRA="$LEAN_PATH"
export TARGET="$target"
python3 build.py | tee status
grep -Fx 'FAIL []' status
grep -Fx 'WAIT []' status
bash base2.sh
bash check.sh
python3 - <<'PY'
import os,hashlib,pathlib
P=pathlib.Path
target=os.environ['TARGET']
for name in P('reduced-'+target+'-project.txt').read_text().splitlines():
 if P('cb',name+'.lean').exists():continue
 assert P('replay',name+'.ok').read_text()==hashlib.sha256(P(name+'.olean').read_bytes()).hexdigest(), name
 assert 'replaying '+name in P('replay',name+'.txt').read_text(), name
for n in ['JPrimes','JFinal']:
 s=P(n+'.log').read_text()
 assert s.count('[propext, Classical.choice, Quot.sound]')>=2,s
print('VERIFIED',target)
PY
