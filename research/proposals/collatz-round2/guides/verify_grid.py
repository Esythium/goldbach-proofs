"""Small deterministic checks of examples and finite identities. No asymptotic claims."""
from fractions import Fraction
from itertools import product

def step(n):
    return n//2 if n%2==0 else (3*n+1)//2
def pair(n,h):
    q=0
    for i in range(h):
        q+=n%2
        n=step(n)
    return n,q
def b(w):
    return 0 if not w else 3**(len(w)-1)+2**w[0]*b(w[1:])
def valid(w,y):
    return (2**sum(w)*y-b(w))%3**len(w)==0
def compatible(u,v):
    return (2**sum(v)*b(u)-2**sum(u)*b(v))%3**min(len(u),len(v))==0
def energy(W,p,d):
    vals=[sum(3**len(w)*p[w] for w in W if valid(w,2*i+1)) for i in range(3**d)]
    assert sum(vals)==3**d*sum(p.values())
    assert sum(v*v for v in vals)==3**d*sum(3**min(len(u),len(v))*p[u]*p[v] for u in W for v in W if compatible(u,v))
    return vals
def changes(t,U):
    def label(n):
        seen=set()
        while n not in seen:
            if n==t: return 1
            seen.add(n)
            n=step(n)
            assert len(seen)<1000
        return 0
    f={n:label(n) for n in range(U,6*U+1)}
    V=sum(f[n]!=f[n+1] for n in range(U,6*U))
    tc=0
    for n in range(U,2*U):
        # On the open cell [n,n+1), split at preimages of integers after
        # rotation and at the seam, checking one rational midpoint per piece.
        mesh={Fraction(n),Fraction(n+1)}
        for r in (2,4):
            for j in range((3*n)//r, (3*n+3)//r+2):
                if n<r*j/3<n+1:
                    mesh.add(Fraction(r*j,3))
        bad=False
        for lo,hi in zip(sorted(mesh),sorted(mesh)[1:]):
            x=3*(lo+hi)/2
            m=x//(2 if x<4*U else 4)
            assert U<=m<2*U
            bad|=f[n]!=f[m]
        if bad:
            assert f[2*n]!=f[2*n+1] or any(f[j]!=f[j+1] for j in range(3*n-3,3*n+2))
            tc+=1
    assert tc<=3*V

if __name__=='__main__':
    print('lift example',[(n,pair(n,10)) for n in (7,8,1031,1032)])
    c=0
    for h in range(9):
        P=2**h
        vals=[pair(n,h) for n in range(9*P+20)]
        for l in (0,1,2,3,7,11):
            B=sum(any(vals[n+i]!=vals[n] for i in range(l)) for n in range(P))
            for a in (0,1,P-1,2*P+1):
                for m in (0,1,P-1,P,2*P+1,5*P):
                    W=sum(any(vals[n+i][0]!=vals[n][0] for i in range(l)) for n in range(a,a+m))
                    assert max(0,m//P-1)*B<=W<=(m//P+1)*B
                    c+=1
    print('interval tests',c)
    for U in range(2,81):
        for t in range(1,min(U,10)):
            changes(t,U)
    print('rotation charge checked for 2≤U≤80, 1≤t<min(U,10)')
    for t in [1,5,7,11,13,17]:
        es=[e for e in range(1,7) if 2**e*t%9 in (4,7)]
        assert len(es)==2 and es[0]<=4 and es[1]<=6
        print('root',t,'children',[(e,(2**e*t-1)//3) for e in es+[es[0]+6]])
    assert max(6*8**3,22*5**3,342*2**3)<15**3
    W=[(1,),(1,3)]
    print('two-word example',energy(W,{w:1 for w in W},2))
    W=[w for k in range(5) for w in product(range(1,5),repeat=k)]
    energy(W,{w:i%5-2 for i,w in enumerate(W)},4)
    seen={}
    for w in W:
        for y in range(1,2*3**4,2):
            if valid(w,y):
                x=(2**sum(w)*y-b(w))//3**len(w)
                assert x>0 and x%2==1 and pair(x,sum(w))==(y,len(w))
                assert (x,y,sum(w)) not in seen
                seen[x,y,sum(w)]=w
    print('word sample',len(W),'words,',len(seen),'decoded paths')
