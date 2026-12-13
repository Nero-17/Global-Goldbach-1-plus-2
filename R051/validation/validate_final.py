"""Run on the Google Cloud Lean host, in the R051 build directory."""
import hashlib
import json
import re
from pathlib import Path


def require(test, reason):
    if not test:
        raise ValueError(reason)


def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()


def names(kind, count):
    lines = Path('runtime-import-' + kind + '.txt').read_text().splitlines()
    require(len(lines) == len(set(lines)) == count, kind + ' count')
    require(all(re.fullmatch(r'[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*', n) for n in lines), kind)
    return set(lines)


def replay(folder, name, digest):
    t = Path(folder) / (name + '.txt')
    require(t.with_suffix('.ok').read_text().strip() == digest, name + ' replay digest')
    log = t.read_text()
    require('replaying ' + name in log.splitlines(), name + ' no replay')
    require(not re.search(r'uncaught exception|leanchecker found a problem|error:', log), name)


new = names('new', 383)
cb = names('cb', 12728)
delta = names('delta', 154)
old = {}
for line in Path('closure.sha256').read_text().splitlines():
    h, n = line.split()
    require(n not in old and re.fullmatch('[0-9a-f]{64}', h), n)
    old[n] = h
require(cb - old.keys() == delta and not new & cb, 'unexpected delta')
manifest = json.loads(Path('cb/SOURCES.json').read_text())['modules']
rows = []
deps = {}
for n in sorted(new):
    src = Path(n + '.lean')
    data = src.read_text()
    require(not re.search(r'\b(sorry|axiom|admit|native_decide)\b', data), n)
    deps[n] = set(re.findall(r'^import\s+(\S+)', data, re.M)) & new
    h = sha(src.with_suffix('.olean'))
    replay('replay', n, h)
    rows.append((n, sha(src), h))
seen = set()
todo = ['JPrimes']
while todo:
    n = todo.pop()
    if n not in seen:
        seen.add(n)
        todo.extend(deps[n])
require(seen == new, 'unreachable ' + str(new - seen))
print('PASS 383 R051 replays and JPrimes reachability', flush=True)
for n in sorted(cb):
    src = Path('cb') / manifest[n]['path']
    require(sha(src) == manifest[n]['sha256'], n + ' source')
    h = sha(src.with_suffix('.olean'))
    if n in delta:
        replay('replayDelta', n, h)
    else:
        require(h == old[n], n + ' R050 cache')
    rows.append((n, manifest[n]['sha256'], h))
print('PASS 154 CB replays and 12574 CB cache digests', flush=True)
s = Path('statements.log').read_text()
require(not re.search(r'error:|uncaught exception', s), 'statements.log')
for theorem in ('first_primes', 'quantitative_all_reduced', 'goldbach_distinct_reduced'):
    line = f"'Ideal51.{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]"
    require(line in s.splitlines(), theorem + ' axioms')
out = Path('verified.tsv')
tmp = out.with_suffix('.tmp')
tmp.write_text(''.join('\t'.join(row) + '\n' for row in rows))
tmp.replace(out)
print('PASS 3 axiom reports', len(rows), 'rows', sha(out))
