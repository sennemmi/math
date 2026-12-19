"""Check all proper cyclic-eight shapes and the eight-label allocation."""
from itertools import combinations, combinations_with_replacement, permutations

from math import comb


M=8

def hist(x,m=M):return tuple(x.count(i) for i in range(m))
def rep(s):return min(tuple(sorted((x+d)%M for x in s)) for d in range(M))
def allh(n,m=M):return {hist(x,m) for x in combinations_with_replacement(range(m),n)}

def injection(s):
    return {hist(tuple((y-x)%M for x,y in zip(s,p))) for p in permutations(range(M),len(s))}

def assigned(s,h):
    N=len(s);c=list(h)
    def visit(i,m):
        if i==N:return True
        for j,x in enumerate(c):
            z=1<<((s[i]+j)%M)
            if not(x and not(m&z)):continue
            c[j]-=1
            if visit(i+1,m|z):c[j]+=1;return True
            c[j]+=1
        return False
    return visit(0,0)

EX={
 (0,4): (0,1,0,4), (0,1,4,5):(0,2,0,8), (0,2,4,6):(1,0,0,50),
 (0,1,2,4,6):(1,0,1,32), (0,1,2,3,4,6):(1,0,2,8), (0,1,2,4,5,6):(1,1,0,28),
}
Iq=allh(2,4)-{(1,0,1,0),(0,1,0,1)}
Qq={h for h in allh(4,4) if sum(i*x for i,x in enumerate(h))%4==0}
Fq=allh(1,4)
def sumsets(A,B):return {tuple(x+y for x,y in zip(a,b)) for a in A for b in B}

def expected(s,h):
    p={j%2 for j,x in enumerate(h) if x}
    if len(p)>1 or s not in EX:return True
    q,i,f,k=EX[s];a=allh(0,4)
    for term,m in ((Qq,q),(Iq,i),(Fq,f)):
        for _ in range(m):a=sumsets(a,term)
    d=next(iter(p));return tuple(h[d+2*j] for j in range(4)) in a

def check_local():
    tested=classes=0
    for k in range(1,8):
        for s in sorted({rep(x) for x in combinations(range(M),k)}):
            U=injection(s);bad=0
            for h in sorted(allh(k)):
                a=assigned(s,h)
                assert a==(h in U)==expected(s,h),(s,h,a)
                bad+=not a;tested+=1
            assert bad==EX.get(s,(0,0,0,0))[3]
            classes+=1
            print(''.join(map(str,s)),'rejected:',bad)
    assert (classes,tested)==(34,20132)
    wrong=allh(8,4)-sumsets(Qq,sumsets(Iq,Iq));manual=set()
    for a,b in ((0,2),(1,3)):
        for n in (1,3,5,7):
            h=[0]*4;h[a]=n;h[b]=8-n;manual.add(tuple(h))
    assert wrong==manual
    assert {h for h in allh(4,4) if assigned((0,2,4,6),tuple(h[i//2] if i%2==0 else 0 for i in range(8)))}==Qq
    print('local exhaustive:',classes,'proper shapes;',tested,'dual enumeration checks; Q+2I:',comb(11,3),'lists,',len(wrong),'rejections')


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    check_local()
