"""Small integer checks for the doubling note. No network or dependency on Lean."""
from collections import Counter
from functools import cache
from math import comb
def step(x):
    return x//2 if x%2==0 else (3*x+1)//2
def trace(x,n):
    odds=[]
    for t in range(n):
        if x%2: odds.append((n-t,x))
        x=step(x)
    return x,odds
def table(n):
    C=Counter()
    P=Counter()
    for x in range(2**n,2**(n+1)):
        y,o=trace(x,n)
        k=len(o)
        C[y,k]+=1
        P[y,k,tuple(o[(k+4)//8:])]+=1
    return C,P
@cache
def G(k,n,y):
    if k==0:return 1
    return sum(G(k-1,n-b,(2**b*y-1)//3) for b in range(1,n+1) if 2**b*y%3==1 and (k==1 or 2**b*y%9!=1))
if __name__=="__main__":
    T=[table(n) for n in range(17)]
    tested=0
    for n,(C,P) in enumerate(T):
        if n<=8:
            for key,v in P.items():
                assert T[2*n][1][key] >= (1<<((key[1]+4)//8))*v
        for (y,k),v in C.items():
            assert G(k,n,y)==v
            if k:
                assert comb(max(0,n-3*k+2),k)<=2*3**(k-1)*v<=comb(n+2*k-1,k)
            for m in range(n,len(T)):
                for d in range(1,k+1):
                    if n+5*d>m+3:break
                    assert comb(m-k-2*d+2,d)*v<=comb(n-k+3*d-1,d)*T[m][0][y,k]
                    tested+=1
                for a,b in [(2,1),(3,1),(3,2),(4,3),(9,5)]:
                    if n*a>b*m:continue
                    d=((a-b)*k+a+2*b)//(3*a+2*b)
                    assert a**d*v<=b**d*T[m][0][y,k]
    print('direct starts',sum(1<<n for n in range(len(T))),'packet classes',sum(len(P) for C,P in T[:9]),'capacity comparisons',tested)
    print('N8(161)',T[8][0][161,4],'T5=47',[x for x in range(256,512) if trace(x,5)[0]==47 and len(trace(x,5)[1])==1])
    for n in [12,16,24]:
        for D in range(1,(n+3)//5+1):
            V=(2*n+2-3*D)**D
            W=(n+2*D-1)**D
            L=sum(max(V-W*2**((k+4)//8),0)*comb(n,k) for k in range(D))
            for k in range(D,D+n//4+1):
                if (V-W)*comb(max(0,n+D+2-4*k),D)>2*3**(D-1)*L and D==2:print('window assuming B<=A',n,D,k,V,W,L)
