"""Exact arithmetic and small examples for the odd-arc note. No W premise is tested."""
from fractions import Fraction as F
from random import Random

z=F(7,5)
u=F(1,65536)
assert 3**12>2**19 and 3**5<2**8 and z*z<2
assert (1+z/(1-z*u))**12 < F(1973,1000)**12 * z**7
assert 2**15849<3**10000<2**15850 and 33**1000<2**401*25**1000
assert (1+F(8,5)*512)/198 < F(512,120)
assert 4*512**2*50 < F(1973,1000)**512 and F(513,512)**2<F(1973,1000)
assert F(1985,1973)**120 > 2*F(102,100)
assert (F(1985,1000)**8 / 3**5)**256 < F(2,3)**5
assert F(8,5)*F(12,19)+F(1,800)<F(102,100)
assert F(102,11000)+F(1,10000)<F(1,100)
assert F(102,100)*48/800**2 < F(1,10000)
assert 1+F(15849,10000)*511>800
q=F(49284,100000)
alpha0=F(15849,10000)
d0=alpha0-F(1,2)
eps=F(1,10**7)
assert (F(922,1000)-2*eps)*d0 > 1+6*eps
assert F(922,1000)*d0 > 1+8*eps
for h,d in [(F(1,100),F(888,1000)),(F(1,1000),F(887,1000))]:
    lower=(3*alpha0-(2-alpha0)*F(586,1000)-F(585,1000)*h)/4
    assert lower*d>1+6*eps
    print('bulk',float(lower),float(d*lower))
lower=(3*alpha0-(2-alpha0)*(F(586,1000)+F(1,1000000)))/4
assert lower*F(887,1000)>1+6*eps
print('frequency',float(lower),float(F(887,1000)*lower))
assert 2*(q+16*F(887,1000)/1984)+F(1,100000)<1
assert 2*F(887,1000)*F(563,1000)<F(999,1000)
assert 2*q+F(35,1000)*F(401,1000)+F(1,100000)<F(9998,10000)
assert F(802,1000)*F(17,983)<F(14,1000)
assert (F(12,10**8) + 2*(1+6*eps)*F(9,1000))/d0 < F(17,1000)
assert F(1,750)*10**14>10**7
assert q > F(2,5)
# Fixed-window example and finite word identities.
x=[7,11,17,13,5]
a=[1,1,2,3]
assert all(2**e*v==3*u+1 for u,v,e in zip(x,x[1:],a))
low=[i for i,t in enumerate(x) if t<=13]
eligible=[j for j in range(len(a)) if any(j<i<=j+2 for i in low)]
assert low==[0,1,3,4] and sum(max(a[j]-2,0) for j in eligible)==1
assert (2**sum(a)*x[-1])**3<=(3**len(a)*x[0])**3*(max(x)+2)
# Check the strip construction by exact rational intersections at smaller synthetic scales.
def strip(w,l,N,cut):
    tau=N+6*l
    p={}
    for r in range(l):
        intervals={}
        x=0
        for i in reversed(range(r,len(w),l)):
            intervals[i]=(x,x+w[i])
            x+=w[i]
        for i,(u,v) in intervals.items():
            if i<cut:continue
            for j,(a,b) in intervals.items():
                z=max(0,min(v+tau,b)-max(u+tau,a))
                if z:
                    assert j<i and (i-j)%l==0
                    s=sum(w[k] for k in range(i,j,-l))
                    assert N+4*l<=s<=N+8*l
                    p[i,j]=z
    for i in range(len(w)):
        assert sum(x for (u,v),x in p.items() if u==i)==(w[i] if i>=cut else 0)
        assert sum(x for (u,v),x in p.items() if v==i)<=w[i]
        assert sum(x for (u,v),x in p.items() if v<=i<u)<=tau*l
    return p
rr=Random(121)
for l in range(1,4):
    for n in (10,20,30):
        w=[F(rr.randrange(109,121)*l,100) for i in range(90)]
        p=strip(w,l,n,n+8*l)
        assert p
print('PASS')
