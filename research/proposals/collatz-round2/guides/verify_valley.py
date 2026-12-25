"""Recheck the two branches and small finite controls. No external data."""
from fractions import Fraction
from itertools import combinations
def orbit(a,p):
    out=[a]
    for _ in range(p):
        a=a//2 if a%2==0 else (3*a+1)//2
        out.append(a)
    return out
def dist(z,m):
    r=z%m
    return min(r,m-r)
def check_case(X):
    T=8
    assert 3**4*(X+1)<=32*3*X
    assert 32<3**5 and 2*(X+1)+2<3*X
    assert 32<=1024/32 and 1024*Fraction(33,32)/32<34
    candidates=[]
    desc={}
    for a in range(X,38,2):
        if 32*dist(32*a,1024)<1024+64*a:
            candidates.append(a)
            below=[i for i,x in enumerate(orbit(a,T)) if x<X]
            if below:desc[a]=min(below)
    print('floor',X,'hits',candidates,'descent',desc)
    return sorted(set(candidates)-set(desc))
assert check_case(33)==[]
assert check_case(31)==[31]
assert orbit(31,8)==[31,47,71,107,161,242,121,182,91]
G=Fraction(256*91,729*31)
assert 1<=G<=Fraction(33,32)
W=Fraction(256,729)*(91-Fraction(1,4))
assert W==Fraction(7744,243)==32-Fraction(32,243)
assert 121*abs(W-32)<2*W
assert 31*G!=W and (31-Fraction(1,4))*G!=W
# Every subset is accounted for, including empty and singleton sets.
count=0
for m in range(2,15):
    for s in range(m//2):
        best=0
        for k in range(m+1):
            for A in combinations(range(m),k):
                count+=1
                if all(min(j-i,m-(j-i))<=s for i,j in combinations(A,2)):
                    best=max(best,k)
        assert best==s+1
print('subset checks',count)
