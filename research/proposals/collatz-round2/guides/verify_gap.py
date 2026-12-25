"""Exact finite checks for the reverse-gap estimates. Python 3.11+, standard library."""
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb


def units(m):
    return (z for z in range(1,m) if z%3)


def child(z,b,keep):
    u=(1<<b)*z-1
    if u%3 or (keep and u%9==0):
        return None
    return u//3


def table(keep,hmax):
    # Terminal G has no restriction at h=0. H requires a unit after every step.
    m=3 if keep else 1
    prior={1:0,2:0} if keep else {0:0}
    out=[]
    for h in range(1,hmax+1):
        limit=4*h if keep else 4*h-2
        nxt={}
        for z in units(3*m):
            legal=[b for b in range(1,7) if child(z,b,keep or h>1) is not None]
            assert len(legal)==(2 if keep or h>1 else 3)
            assert legal[0] <= (4 if keep or h>1 else 2)
            nxt[z]=min(b+prior[u%m] for b in range(1,limit+1)
                       if (u:=child(z,b,keep or h>1)) is not None)
            assert nxt[z] <= limit
        worst=max(nxt.values())
        print("H" if keep else "G",h,"mod",3*m,"units",len(nxt),"max",worst,
              "first worst",min(z for z in nxt if nxt[z]==worst),
              "distribution",sorted(Counter(nxt.values()).items()))
        prior,m=nxt,m*3
        out.append(nxt)
    return out


def G(h,n,z):
    return reduced(h,n,z%(3**h))


@cache
def reduced(h,n,z):
    if h==0:
        return 1
    if h>n:
        return 0
    return sum(G(h-1,n-b,u) for b in range(1,n+1)
               if (u:=child(z,b,h>1)) is not None)


def direct(n):
    odds=Counter()
    all_y=Counter()
    for x in range(1<<n,2<<n):
        y=x
        for _ in range(n):
            y=(3*y+1)//2 if y%2 else y//2
        all_y[y]+=1
        if x%2:
            odds[y]+=1
    return all_y,odds


def check():
    term=table(False,5)
    cont=table(True,5)
    assert [max(a.values()) for a in term]==[2,6,9,11,14]
    assert [max(a.values()) for a in cont]==[4,7,10,12,14]
    assert term[1][7]==6 and cont[4][79]==14
    rank=[b for b in range(1,13) if child(11,b,True) is not None]
    assert rank==[1,3,7,9]
    print("Nonfinal at z=11",rank)
    print("Two checks",G(2,3,17),G(2,6,16))
    tests=0
    for n in range(37):
        if n<=13:
            counts,odds=direct(n)
        for k in range(1,7):
            q=2*3**(k-1)
            for r in units(3**k):
                y=3**k+r
                count=G(k,n,y)
                if n<=13:
                    assert counts[y]==count
                    if n:
                        assert 3**(k-1)*odds[y] <= comb(n-1+3*(k-1),k-1)
                assert comb(max(0,n+2-3*k),k)<=q*count<=comb(n+2*k-1,k)
                if n>=6*k*k:
                    assert n*abs(q*count-comb(n,k))<=3*k*k*comb(n,k)
                if 5*n>=14*k:
                    assert count>0
                for t in (Fraction(1,3),Fraction(1,2),Fraction(7,8)):
                    assert t**n*count<=((t+t**3)/(1-t**6))**(k-1)*t/(1-t**2)
                tests+=1
    print("PASS",tests,"uniform checks, n=0..36, k=1..6, all band units")
    print("Direct shortcut-map comparison and odd-start bound for n=0..13 (odd bound n>0)")
    print("Numerical checks only. The reductions and estimates still require proof.")


if __name__=="__main__":
    check()
