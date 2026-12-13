"""Check the rational comparison only. Manuscript 83b9d31, finite-sieve.tex
lines 214-238. Replace C by 20/(L+104), keep H as printed.
Run with Python 3 without -O. No external packages required.
"""
from fractions import Fraction as Q
def add(p,q):
 r=[Q(0)]*max(len(p),len(q))
 for v in (p,q):
  for i,c in enumerate(v):r[i]+=c
 return r
def mul(*args):
 r=[Q(1)]
 for v in args:
  w=[Q(0)]*(len(r)+len(v)-1)
  for i,c in enumerate(r):
   for j,d in enumerate(v):w[i+j]+=c*d
  r=w
 return r
def power(p,n):return mul(*([p]*n))
def P(x,n):
 return [Q(x)**i/factorial(i) for i in range(n+1)]
from math import factorial
L=[Q('42.83'),Q(1)]
a=Q(3,32)
A=Q('.74130')/a
def check(delta):
 # I - T - 20/(L+104) - H - R - delta
 terms=[
 ([A*Q('.403893')-Q('1.6324')-Q('1.533')-delta],[1]),
 ([2*A-2],L),
 ([-A*125**2],add(power(L,3),[125**3])),
 ([-4*A],power(add(L,[-23]),2)),
 ([-A*Q('.000507')],[1,Q('.13')]),
 (mul([Q('.0067')],[Q('.66'),-1]),[1,0,0,0,1]),
 (mul([-Q(9,64)*Q(54,53)*Q('.561')],L),add([100],mul([Q('55.44')],P(a,4)))),
 ([-Q('.003147')],P('.1766',3)),
 ([-Q('.044896')],P('.2995',3)),
 ([-20],add(L,[104])),
 ([Q('.097')],[1,Q(1,15),Q(1,400)]),
 ([-Q('.099')],add([1],power(mul([Q(1,25)],add(L,[-44])),2)))]
 n=[0];d=[1]
 for u,v in terms:
  n=add(mul(n,v),mul(d,u));d=mul(d,v)
 assert all(x>0 for x in d)
 # A second evaluation of the manuscript expressions at 27 distinct t.
 def ev(poly,x):
  return sum(c*x**i for i,c in enumerate(poly))
 for t in map(Q,range(27)):
  l=t+Q('42.83')
  f=125**2/(l**3+125**3)+4/(l-23)**2
  income=A*(Q('.404')+2/l-f-Q('.000107')-Q('.000507')/(1+Q('.13')*t))+Q('.0067')*(Q('.66')-t)/(1+t**4)
  def exp_poly(x,m):return sum(x**j/factorial(j) for j in range(m+1))
  terminal=l*9/64*54/53*Q('.561')/(100+Q('55.44')*exp_poly(a*t,4))+Q('.003147')/exp_poly(Q('.1766')*t,3)+Q('.044896')/exp_poly(Q('.2995')*t,3)
  high=Q('1.633')-Q('.097')/(1+t/15+t*t/400)-Q('.0006')
  radial=Q('1.533')+2/l+Q('.099')/(1+((l-44)/25)**2)
  assert ev(n,t)==ev(d,t)*(income-terminal-20/(l+104)-high-radial-delta)
 assert len(d)==len(n)==27
 coeff=mul(n,power([1,1],21))
 assert len(coeff)==48 and min(coeff)>0
 assert delta>Q('.00018')*Q('7.953')
 print('Strict lower bound in scaled units:',delta)
 print('Positive coefficients:',len(coeff),'of',len(coeff))
 print('Minimum coefficient (exact):',min(coeff))
 print('After normalization, assuming L*V(z) < 7.953:',delta/Q('7.953'))
if __name__=='__main__':
 check(Q('.0015'))
