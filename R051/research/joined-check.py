"""Independent exact verification of the joined ordinary/switching plan.
Run python joined-check.py [joined.csv [ledger.csv]]. No generating routines imported.
"""
import csv
import hashlib
from fractions import Fraction as F
from pathlib import Path
import sys

root = Path(__file__).resolve().parent
data = Path(sys.argv[1]) if len(sys.argv)>1 else root.parent/'joined.csv'
ledger = Path(sys.argv[2]) if len(sys.argv)>2 else root.parent/'ledger.csv'
def read(path):
    print(path.name, hashlib.sha256(path.read_bytes()).hexdigest())
    with path.open(encoding='utf-8-sig',newline='') as fp:
        return list(csv.DictReader(fp))
def require(test, error):
    if not test:
        raise ValueError(error)
def ceilroot(n):
    a,b=0,n
    while a+1<b:
        m=(a+b)//2
        if m**3>=n: b=m
        else: a=m
    require((b-1)**3<n<=b**3, ('cube root',n,b))
    return b
def ab(row):
    return int(row['low_inclusive']),int(row['high_exclusive'])-1
def zy(row):
    return int(row['z']),int(row['y'])
raw=[t for t in read(ledger) if int(t['row'])>=98]
rows={int(t['row']):t for t in raw}
require(len(raw)==907 and set(rows)==set(range(98,1005)), 'ledger ID coverage')
for i,t in rows.items():
    a,b=ab(t)
    z,y=zy(t)
    require(2<=z<=59 and z<=y and 0<a<=b<z*y**3, ('geometry',i))
    require(int(t['ordinary_low_inclusive'])<=a<=b<int(t['ordinary_high_exclusive']), ('ordinary window',i))
    require(F(t['ordinary_lower'])-F(t['switch_upper'])==F(t['margin']), ('raw price',i))
plan=read(data)
allparts=[]
expected=2628072000000
for number,p in enumerate(plan,1):
    o,i,j,l,r,t=(int(p[k]) for k in ('source','left','right','lo','hi','tangent'))
    if l<expected: print('overlap',number-1,number,l,expected-1)
    require(l<=expected<=r and (number>1 or l==expected), ('integer covering',number,expected,l,r))
    expected=r+1
    z,y=zy(rows[o])
    require(zy(rows[i])==zy(rows[j])==(z,y), ('inconsistent cutoffs',number))
    require(r<z*y**3, ('target geometry',number))
    aa,bb=(int(rows[o][k]) for k in ('ordinary_low_inclusive','ordinary_high_exclusive'))
    require(0<aa<=l,('ordinary left edge',number))
    u,v=min(y,ceilroot(r+1)),min(y,ceilroot(bb))
    fee=F(215,3)*max(u-v,0)*(F(1,v*v)+F(2,l))
    lower=F(rows[o]['ordinary_lower'])-fee
    a,A=ab(rows[i])
    b,B=ab(rows[j])
    U,V=F(rows[i]['switch_upper']),F(rows[j]['switch_upper'])
    require(U>=0 and V>=0, ('negative price',number))
    if i==j:
        require(a<=l<=r<=A and t==0,('direct row',number,l,r,a,A,t))
        upper=U*a/l
    else:
        require(A<=l<=r<=B and A<B and t>0,('interpolation',number,A,l,r,B,t))
        prices=[]
        for n in (l,r):
            den=(B-A)*t*t*(3*n-2*t)
            require(den>0,('tangent positivity',number,n,t))
            bill=(B-n)*A*A*a*U+(n-A)*B*B*b*V
            require(bill<=(lower-F(1,1000))*den,('tangent payment',number,n))
            prices.append(bill/den)
        upper=max(prices)
    margin=lower-upper
    require(margin>=F(1,1000),('gap',number,margin))
    require(margin==F(p['margin']),('recorded margin',number,margin,F(p['margin']),float(margin-F(p['margin']))))
    allparts.append(dict(z=z,y=y,o=o,i=i,j=j,l=l,r=r,m=margin,fee=fee,number=number))
require(expected==4002000000000000000,'right edge')
def report(label,parts):
    ordinary={h['o'] for h in parts}
    switching={h[k] for h in parts for k in ('i','j')}
    worst=min(parts,key=lambda h:h['m'])
    print(label,parts[0]['l'],parts[-1]['r'],len(parts),len(ordinary),len(switching),
          len(ordinary|switching),sum(h['i']==h['j'] for h in parts),
          sum(h['fee']>0 for h in parts),worst['number'],format(float(worst['m']),'.15g'))
print('Z start end segments ordinary switches union direct charged argmin minimum')
for z in sorted({h['z'] for h in allparts}):
    parts=[h for h in allparts if h['z']==z]
    require(all(a['r']+1>=b['l'] for a,b in zip(parts,parts[1:])),('noncontiguous Z',z))
    report(z,parts)
report('ALL',allparts)
print('minimum',min(allparts,key=lambda h:h['m']))
print('max fee',max(allparts,key=lambda h:h['fee']))
print('ACCEPT')

