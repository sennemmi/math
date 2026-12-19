#!/usr/bin/env python3
"""Independent finite witness checks for the odd-index subgroup extension."""
from itertools import combinations, permutations


def match_core(k, a, b):
    R, C = ((set(range(k))-set(x)) for x in (a,b))
    if not R:
        return []
    R=sorted(R)
    for C1 in permutations(sorted(C)):
        E=list(zip(R,C1))
        if len({(r+c)%k for r,c in E})==len(R):
            return E
    return None


def transfer(k,g,E):
    u,m=k//2,g//2
    n=k*g
    A={j:j+g*((j*j+j+3)%k) for j in range(1,g)}
    z=sorted(set(range(k))-{(r+c)%k for r,c in E})
    assert len(z)>=2
    B={m+1:(g*z[0]-A[m])%n,1:(g*z[1]-A[g-1])%n}
    for j in range(1,g):
        q=j
        pending=[]
        while q not in B:
            assert q!=0 and q not in pending
            pending.append(q)
            q=(q+m)%g
        while pending:
            q=pending.pop()
            kq=(q+m)%g
            B[q]=(B[kq]+A[kq]-A[q-1]+u*g)%n
    assert all(B[j]%g==j for j in range(1,g))
    result=[(g*r,g*c) for r,c in E]
    for j in range(1,g):
        a=(A[j]-g*(k-1))%n
        b=(B[j]-g*u)%n
        for i in range(k-1):
            col=i+(i>=u)
            result.append(((a+g*i)%n,(b+g*col)%n))
        result.append((A[j],B[j+1 if j+1<g else 1]))
    return result


def main():
    count=0
    for k in (2,4,6,8):
        for holes in range(2,min(4,k)+1):
            for a in combinations(range(k),holes):
                for b in combinations(range(k),holes):
                    E=match_core(k,a,b)
                    if E is None:
                        continue
                    for g in (3,5,7,9,15):
                        n=k*g
                        F=transfer(k,g,E)
                        assert len(F)==n-holes
                        assert {r for r,_ in F}==set(range(n))-{g*i for i in a}
                        assert {c for _,c in F}==set(range(n))-{g*i for i in b}
                        assert len({(r+c)%n for r,c in F})==len(F)
                        count+=1
    print(f"independent odd-index full transfers={count}")


if __name__=="__main__":
    main()
