set -eu
base=$PWD
ulimit -s 262144
ulimit -Sn 65536
export PATH="/mnt/q248/lean-4.36.0-linux/bin:$PATH"
ML=$(printf '%s:' /mnt/q248/codespace/.lake/packages/*/.lake/build/lib/lean)
export LEAN_PATH="$PWD:$PWD/cb:$PWD/cb/lean:$PWD/cb/ThirdParty:$ML$PWD/deps/Migrated/ternary-goldbach/elliotglazer/.lake/build/lib/lean:$PWD/deps/.lake/build/lib/lean:$PWD/deps/Migrated/Visio-Vanitas/buchstab-switching/k2/.lake/build/lib/lean"

mkdir -p replayCB
cd cb
export LEAN_PATH="$PWD:$LEAN_PATH"
for n in BGapCell BGapConditional BGapInterval BVolume SqAdapter SqCap SqLight SqRepresent SqResidue SqRow; do
leanchecker -v "$n" > "../replayCB/$n.txt" 2>&1
echo "PASS $n"
done
date -u
