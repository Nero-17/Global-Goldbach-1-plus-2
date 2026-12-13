"""Exact rational audit of the four-case extension, independent of row prices."""
import csv
from fractions import Fraction as Q
from math import factorial, prod
from pathlib import Path
from collections import defaultdict

base = Path(__file__).resolve().parent
src = base.parent / 'ledger.csv'
if not src.exists():
    src = base.parent / 'proof48/docs/ledger.csv'
with src.open(encoding='utf8') as fd:
    rows = list(csv.DictReader(fd))[98:]
assert len(rows) == 907
upper = defaultdict(int)
for r in rows:
    key = int(r["z"]), int(r["y"])
    upper[key] = max(upper[key], int(r["high_exclusive"]))
assert len(upper) == 46
assert set(z for z,y in upper) == {19,23,29,41,43,47,53,59}
assert Q(15,210)+Q(15,13000)<Q(73,1000)
assert Q(5001,5000)**2 < Q(10007,10000)
assert Q(5,4)**3 >= Q(9,5) and Q(3,4)**2*Q(5,4)**3 >= 1
assert Q(73,1000)*43*2 < 28
assert 2*sum(Q(1,(2*i+1)*3**(2*i+1)) for i in range(3)) > Q(69,100)
limits = {19:(561,159,2416,31),23:(1464,266,2280,43),29:(3475,465,2170,43),41:(44263,1261,1800,43)}
for z in sorted({z for z,y in upper}):
    primes = [p for p in range(3,z) if all(p%d for d in range(2,p))]
    low, up, vol, log = limits[min(z,41)]
    v = prod(Q(p-2,p-1) for p in primes)
    h = Q(69,100)*(prod(primes).bit_length()-1)
    c = 6*(Q(3,5)-Q(115,386)+Q(1,16)+2**len(primes)*(Q(25,193)*h-Q(1,16)))
    assert v>=Q(vol,10000) and c>=low
    assert Q(low,up)>Q(3*73*log,8000)/Q(vol,10000)
    maximum=max(n for (zz,y),n in upper.items() if zz==z)
    assert maximum<=up**6 and maximum < sum(Q(log**k,factorial(k)) for k in range(105))
    if z==19:
        assert maximum<=16*10**12
    print(z,low,up,vol,log,maximum)
assert 13000**3 < 2628072000000
for r in rows:
    z,y,A,B=(int(r[k]) for k in ['z','y','ordinary_low_inclusive','ordinary_high_exclusive'])
    assert 2628072000000<=A and 10007*A<=10000*B and 5*upper[z,y]<=9*B
    assert int(r['high_exclusive'])<=z*y**3
print('All 907 source rows checked.')

# The zero-penalty alternative to the 190-interval comparison. Work
# independently of the selector and check the chord at both ends.
lookup = {int(row['row']): row for row in rows}
if not (base/'lit-joined.csv').exists():
    print('No optional 189-interval CSV supplied. For the main proof use verify-R051.py.')
    raise SystemExit(0)
with (base/'lit-joined.csv').open(encoding='utf8') as fd:
    plan = list(csv.DictReader(fd))
names = ('source','left','right','lo','hi','tangent')
ordinary, switching = set(), set()
end = 2628072000000-1
for item in plan:
    i,j,k,x,y,t = (int(item[f]) for f in names)
    s,a,b = (lookup[u] for u in (i,j,k))
    assert x <= end+1 and x <= y and y > end
    end = y
    assert all(s[f] == a[f] == b[f] for f in ('z','y'))
    z,Y = int(s['z']),int(s['y'])
    assert int(s['ordinary_low_inclusive'])<=x and y<min(z*Y**3,upper[z,Y])
    A,B = int(a['high_exclusive'])-1,int(b['high_exclusive'])-1
    pa,pb = (int(v['low_inclusive'])*Q(v['switch_upper']) for v in (a,b))
    if j == k:
        assert int(a['low_inclusive']) <= x and y<=A
        price = pa/x
    else:
        assert A<=x<=y<=B and 3*x>2*t>0
        price = max(((B-u)*pa*A**2+(u-A)*pb*B**2)/((B-A)*t**2*(3*u-2*t)) for u in (x,y))
    assert Q(s['ordinary_lower'])-price == Q(item['margin']) >= Q(1,1000)
    ordinary.add((s['ordinary_low_inclusive'],s['ordinary_high_exclusive'],z,Y))
    switching.update([j,k])
assert end == 4002000000000000000-1
print(len(plan),len(ordinary),len(switching),min(Q(r['margin']) for r in plan))
