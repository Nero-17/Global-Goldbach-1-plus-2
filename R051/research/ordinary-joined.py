import csv
from pathlib import Path
from fractions import Fraction as F
base=Path(__file__).resolve().parent
r={int(a["row"]):a for a in csv.DictReader((base.parent/'ledger.csv').open())}
def field(q):return lambda i:int(r[i][q])
Z,Y,A,B,a,b=map(field,["z","y","ordinary_low_inclusive","ordinary_high_exclusive","low_inclusive","high_exclusive"])
U=lambda i:F(r[i]["switch_upper"])
P=lambda i:F(r[i]["ordinary_lower"])
def root(n):
 l,h=0,2**21
 while h>l+1:
  m=(l+h)//2
  if m**3<n:l=m
  else:h=m
 assert (h-1)**3<n<=h**3
 return h
out=[];hi=2628072000000-1
for t in csv.DictReader((base.parent/'joined.csv').open()):
 i,j,k,x,y,d=[int(t[n]) for n in ('source','left','right','lo','hi','tangent')]
 assert x<=hi+1 and x<=y and y>hi
 hi=y
 assert Z(i)==Z(j)==Z(k) and Y(i)==Y(j)==Y(k) and 19<=Z(i)<=59 and Z(i)<=Y(i)
 assert A(i)<=x and y+1<=Z(i)*Y(i)**3 and y**2<A(i)**3
 v=min(Y(i),root(B(i)));u=min(Y(i),root(y+1))
 correction=F(215,3)*max(0,u-v)*(F(1,v*v)+F(2,x))
 if j==k:
  assert a(j)<=x<=y<b(j)
  cost=U(j)
 else:
  l,h=b(j)-1,b(k)-1
  assert l<=x<=y<=h and 3*x>2*d>0
  cost=max(((h-n)*a(j)*l*l*U(j)+(n-l)*a(k)*h*h*U(k))/((h-l)*d*d*(3*n-2*d)) for n in (x,y))
 actual=P(i)-correction-cost
 assert actual==F(t['margin'])
 assert actual>=F(1,1000)
 out.append((actual,i,j,k,x,y,correction))
assert hi==4002000000000000000-1
print(len(out),len(set(e[1] for e in out)),len(set(A(e[1]) for e in out)),len(set(s for e in out for s in e[2:4])))
print('min',float(min(out)[0]),min(out)[1:6],'max penalty',float(max(e[-1] for e in out)))
