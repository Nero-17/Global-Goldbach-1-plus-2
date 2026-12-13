"""Reconstruct the entire finite comparison from the table printed in the manuscript."""
from fractions import Fraction as Q
from pathlib import Path
import csv, re, hashlib
base=Path(__file__).resolve().parent
tex=(base.parent/'main.tex').read_text(encoding='utf8')
ledger=base/'ledger.csv'
assert hashlib.sha256(ledger.read_bytes()).hexdigest()=='193b747da56a18c614907dba9d351ba5572a6100aab1fd2fff37d1fbc039aa9d'
data={int(t['row']):t for t in csv.DictReader(ledger.open()) if int(t['row'])>=98}
def col(n,ty=int):return {i:ty(r[n])for i,r in data.items()}
a,b,c,d,Z,Y=[col(n)for n in 'low_inclusive high_exclusive ordinary_low_inclusive ordinary_high_exclusive z y'.split()]
L=col('ordinary_lower',Q);U=col('switch_upper',Q)
def ceilcube(n):
 l,r=0,1
 while r**3<n:r*=2
 while l+1<r:
  k=(l+r)//2
  if k**3<n:l=k
  else:r=k
 return r
lines=[]
for line in tex.splitlines():
 if r'\!/\!' not in line: continue
 first,z,y,items=line.split('&')
 if first.strip():lines.append([int(first),int(z),int(y),[]])
 lines[-1][-1].extend((int(i),int(k),bool(star))for i,k,star in re.findall(r'(\d+)\\!/\\!(\d+)(\^\{\*\})?',items))
assert len(lines)==46
cursor=2628072000000
out=[];sources=set();prices=set();overlaps=[]
for first,z,y,items in lines:
 l=a[first]
 assert l<=cursor
 if l<cursor:overlaps.append((l,cursor-1))
 marked=[k for i,k,s in items if s]
 assert marked[0]==first and marked[-1]==items[-1][1]
 prices.update(marked)
 for index,(i,k,star) in enumerate(items):
  r=b[k]-1
  assert c[i]<=l<=r<z*y**3 and r<4002000000000000000 and r*r<c[i]**3
  sources.add((c[i],d[i],Z[i],Y[i],L[i]))
  u=min(y,ceilcube(r+1));v=min(y,ceilcube(d[i]))
  debit=Q(215,3)*max(u-v,0)*(Q(1,v*v)+Q(2,l))
  if not index:
   j=h=first;assert k==first;t=0
   fee=U[k]*a[k]/l
  else:
   j=max(g for g in marked if g<k)
   h=min(g for g in marked if g>=k)
   A=b[j]-1;B=b[h]-1
   assert A<l<=r<=B
   def P(n):return (B-n)*a[j]*A*A*U[j]+(n-A)*a[h]*B*B*U[h]
   slope=P(1)-P(0)
   t=max(l,min(r,round(-3*P(0)/(2*slope)))) if slope>0 else l
   assert 3*l>2*t
   fee=max(P(n)/((B-A)*t*t*(3*n-2*t))for n in (l,r))
  assert all((Z[q],Y[q])==(z,y)for q in (j,h,i,k))
  gap=L[i]-debit-fee
  assert gap>Q(10009,10**7)
  out.append([i,j,h,l,r,t,gap]);l=r+1
 cursor=l
assert (len(out),len(sources),len(prices),cursor)==(190,151,132,4002000000000000000)
assert overlaps==[(200000000000000000,200099999999999999)]
with (base/'joined.csv').open() as f:
 rows=list(csv.reader(f))[1:]
 assert [list(map(str,line))for line in out]==rows
print('PASS',len(out),len(sources),len(prices),cursor,overlaps)
print('Minimum margin',min(out,key=lambda r:r[-1]))
