"""Deterministic checks, no network or external packages. Bounds are not proved by this program."""
from collections import Counter
from functools import lru_cache
from math import comb
def step(x):
    return (3*x+1)//2 if x%2 else x//2
def choices(z, stop, terminal=False):
    for b in range(1,stop+1):
        a=(z<<b)-1
        if a%3==0 and (terminal or a%9):
            yield b
@lru_cache(None)
def inverse(n,k,r):
    if k==0:return 1
    if n<k or r%3==0:return 0
    return sum(inverse(n-b,k-1,(((r<<b)-1)//3)%(3**(k-1)))
               for b in choices(r,n-k+1,k==1))
def check():
    # The old pointwise claim b_j >= 3j - 2 fails already at (z,j)=(11,2).
    assert list(choices(11,9))==[1,3,7,9]
    for z in (1,2,4,5,7,8):
        row=list(choices(z,120))
        assert len(row)==40 and all(3*j-3<=b<=3*j+1 for j,b in enumerate(row,1))
    trials=0
    for n in range(18):
        cnt=Counter()
        for x in range(1<<n,2<<n):
            y=x
            for i in range(n):y=step(y)
            cnt[y]+=1
        for k in range(1,min(n,8)+1):
            m=3**k
            for y in range(m+1,2*m):
                if y%3==0:continue
                count=inverse(n,k,y%m)
                assert cnt[y]==count,(n,k,y,count,cnt[y])
                v=2*3**(k-1)*count
                assert comb(max(0,n-3*k+2),k)<=v<=comb(n+2*k-1,k)
                trials+=1
    print('Forward enumeration, inverse recursion and two envelopes:',trials)
    tests=0
    for k in range(1,7):
        for y in range(1,3**k):
            if y%3==0:continue
            for j in (12,16,24,36,47,60,72):
                a,b=inverse(j,k,y),inverse(2*j,k,y)
                d=min(k,j//12)
                assert 3**d*a<=2**d*b
                assert (2**((k+4)//8))*a<=b
                tests+=1
    print('Doubling, fixed moduli and varying budgets:',tests)
    print('Counterexample to old gap estimate z=11:',list(choices(11,9)))
if __name__=="__main__":check()
