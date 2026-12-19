"""Strict integer-only replay for the five- and six-element proof DAGs."""
import gzip, json
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
from pathlib import Path

def configure(n,plain):
    global N,D,Z,PERMS,SYM,ED,BAD,ROOT
    assert n in (5,6)
    assert plain or n==6
    N=n; D=2*(n-1); Z=(0,)*D
    PERMS=tuple(permutations(range(N)))
    SYM=tuple(p for p in PERMS if p[0]<2 and p[1]<2)
    ED=tuple(combinations(range(N),2))
    BAD=tuple(diff(i,j,s) for s in range(2) for i,j in ED)
    if not plain:BAD+=tuple(collision(0,i,j) for i,j in ED[1:])
    ROOT=(collision(0,0,1),)
    basis.cache_clear()

def diff(a,b,i):
    v=[0]*D
    if a:v[(N-1)*i+a-1]+=1
    if b:v[(N-1)*i+b-1]-=1
    return tuple(v)

def collision(k,i,j):
    o,p=divmod(k,len(PERMS));pi=PERMS[p]
    a,b=diff(i,j,0),diff(pi[i],pi[j],1)
    return tuple((1+o)*u+(2-o)*v for u,v in zip(a,b))

def bezout(a,b):
    x,y,u,v=1,0,0,1
    while b:
        q,r=divmod(a,b);a,b=b,r;x,u=u,x-q*u;y,v=v,y-q*v
    return (a,x,y) if a>0 else (-a,-x,-y)

@lru_cache(maxsize=24000)
def basis(rows):
    """Use 2x2 unimodular Bezout transformations, not the generator's swap loop."""
    a=list(rows);k=0
    for j in range(D):
        p=next((p for p in range(k,len(a)) if a[p][j]),None)
        if p is None:continue
        a[k],a[p]=a[p],a[k]
        for p in range(k+1,len(a)):
            if not a[p][j]:continue
            r,s=a[k],a[p];d,x,y=bezout(r[j],s[j]);q1=s[j]//d;q2=r[j]//d
            a[k]=tuple(x*u+y*v for u,v in zip(r,s))
            a[p]=tuple(q2*v-q1*u for u,v in zip(r,s))
        r=a[k]
        if r[j]<0:r=a[k]=tuple(-x for x in r)
        for p in range(k):
            q=a[p][j]//r[j]
            if q:a[p]=tuple(u-q*v for u,v in zip(a[p],r))
        k+=1
        if k==len(a):break
    return tuple(a[:k])

def reduce(M,v):
    for row in M:
        p=next(i for i,a in enumerate(row) if a)
        q=v[p]//row[p]
        if q:v=tuple(a-q*b for a,b in zip(v,row))
    return v

def inverse(p):return tuple(p.index(i) for i in range(N))

def move(M,p):
    def row(v):
        w=[0]*D
        for i in range(2):
            for j in range(1,N):
                d=v[(N-1)*i+j-1]
                if p[j]:w[(N-1)*i+p[j]-1]+=d
                if p[0]:w[(N-1)*i+p[0]-1]-=d
        return tuple(w)
    return basis(tuple(row(v) for v in M))



def index(i, bound):
    assert type(i) is int and 0 <= i < bound, "index out of range or cyclic edge"
    return i


def replay(record, n, proved):
    assert record["version"] == "KR3-2" and record["pure"] is True
    assert type(record["n"]) is int and record["n"] == n
    assert record["plain"] is (n == 5)
    assert n == 5 or 5 in proved, "unique-collision root requires size five"
    configure(n, n == 5)
    trace = record["trace"]
    split = index(record["split"], 2 * len(PERMS))
    assert sorted(j for j, _ in record["branches"]) == list(range(len(ED))), "root coverage"
    assert PERMS[split] == (0, 2, 1, *range(3, n)), 'unexpected initial split'
    root = basis(ROOT)
    seen, counts = {}, Counter()

    def visit(z, M):
        index(z, len(trace))
        if z in seen:
            assert seen[z] == M, "inconsistent incoming lattice"
            return
        tag, *data = trace[z]
        assert type(tag) is int and tag in (0, 3, 4), "unrecognized proof rule"
        counts[tag] += 1
        if tag == 0:
            i, = data
            assert reduce(M, BAD[index(i, len(BAD))]) == Z, "invalid integer leaf"
        elif tag == 3:
            target, p, q = data
            T = move(M, SYM[index(p, len(SYM))])
            visit(index(target, z), move(T, inverse(SYM[index(q, len(SYM))])))
        else:
            k, children = data
            index(k, 2 * len(PERMS))
            assert len(children) == len(ED), "split coverage"
            for (i, j), child in zip(ED, children):
                visit(index(child, z), basis(M + (collision(k, i, j),)))
        seen[z] = M

    for j, z in record["branches"]:
        visit(z, basis(root + (collision(split, *ED[index(j, len(ED))]),)))
    assert len(seen) == len(trace), "unreachable records"
    return counts


def controls(proof):
    from copy import deepcopy
    # The first branch in the released five-point trace goes straight to a leaf.
    j, z = proof["branches"][0]
    configure(5, True)
    M = basis(ROOT + (collision(proof["split"], *ED[j]),))
    bad = next(i for i, v in enumerate(BAD) if reduce(M, v) != Z)
    for change, reason in (([0, bad], "invalid integer leaf"),
                           ([3, z, 0, 0], "cyclic edge"), ([2, 1], "unrecognized"),
                           (None, "root coverage")):
        r = deepcopy(proof)
        if change is None:
            r["branches"].pop()
        else:
            r["trace"][z] = change
        try:
            replay(r, 5, set())
        except AssertionError as exc:
            assert reason in str(exc), (reason, exc)
        else:
            raise ValueError("invalid proof accepted")
    print("Rejected invalid leaf, cycle, unauthorized rule and missing branch")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    proved = set()
    for n, expected in [(5, (7549, 634, 3149)), (6, (82273, 4415, 19518))]:
        with gzip.open(Path(__file__).with_name(f"n{n}_pure.raw.gz"), "rt", encoding="utf8") as f:
            proof, = (x for x in map(json.loads, f) if x.get("type") == "proof")
        if n == 5:
            controls(proof)
        counts = replay(proof, n, proved)
        assert tuple(counts[t] for t in (0, 3, 4)) == expected
        proved.add(n)
        print(f"n={n} root branches={len(ED)} records={sum(expected)} leaf/transport/split={expected}")
