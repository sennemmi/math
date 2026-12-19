#!/usr/bin/env python3
"""Independent integer replay for 9fe4e9b/9473479; no project imports."""
from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import gcd, isqrt, prod
from random import Random


def sieve(cap):
    prime = bytearray([1]) * (cap + 1)
    prime[:2] = b'\0\0'
    for p in range(2, isqrt(cap) + 1):
        if prime[p]:
            prime[p*p::p] = b'\0' * (1 + (cap-p*p)//p)
    return [i for i in range(cap + 1) if prime[i]]


# Construct primitive height shells along the four sides of the square.
def shell(h):
    if h == 1:
        return [(1, -1)]
    return ([(h, sign*b) for sign in [-1, 1] for b in range(1, h) if gcd(b,h)==1]
            + [(a, sign*h) for sign in [-1, 1] for a in range(1, h) if gcd(a,h)==1])


def cumulative(seq, needed, fallback):
    out = [0]
    for v in seq:
        if len(out) > needed:
            break
        out.append(out[-1] + v)
    while len(out) <= needed:
        out.append(out[-1] + fallback)
    return out


profiles = []
for low in range(1, 17):
    for step in ([2] if low == 1 else range(1, 2*low+1)):
        table = []
        for h in range(low, 39):
            prim = shell(h)
            blocked, improved = [], []
            for a,b in prim:
                activation = 2*low*abs(a-b) + step*(a+abs(b))
                if (a-b) % step or (step == 1 and b < 0):
                    blocked.append(activation)
                elif step == 1:
                    improved.append(activation)
            table.append((h,len(prim),sorted(blocked),sorted(improved)))
        profiles.append(table)


def support_bound(k, mode):
    s = k-1
    if mode in ("prefix", "positive"):
        seq = ((k//h if mode == "prefix" else 1+(s-1)//h)
               for h in range(2,k+1) for a,b in shell(h) if b>0)
        return cumulative(seq,s,1)
    assert mode == "signed"
    out = [q*(1+s//17) for q in range(k)]
    for table in profiles:
        seq = []
        for h,total,bad,imp in table:
            b = bisect_right(bad,2*s)
            i = bisect_right(imp,2*s)
            seq += [(1+s//h)]*min(total-b-i,s-len(seq))
            seq += [(1+(s-1)//h)]*min(i,s-len(seq))
            if len(seq)==s:
                break
        p = cumulative(seq,s,1+s//39)
        out = [max(u,v) for u,v in zip(out,p)]
    return out


def occurrence_cap(m,cost):
    # Invert m j(j-1)+2 j t in a single integer operation.
    j = (1 + isqrt(1 + (4*cost)//m))//2
    return min(m*m, j*m + (cost-m*j*(j-1))//(2*j))


def matching_slack(m,P,extra=0):
    B = occurrence_cap(m,m*P[m-1])
    caps = [0]*(1+m)
    for q in range(1,m+1):
        load = min(m,occurrence_cap(m,q*P[q-1])//q)
        caps[load] = q
    T = caps + [0]
    for C in range(m,-1,-1):
        T[C] = max(T[C], T[C+1])
    best = -m
    for C in range(0,m-18):
        R = m-12-T[m-C-18]
        C0 = m-6-extra-2*T[C+1]
        if R>0 and C0>=0:
            best = max(best,m-1-2*((B-m)//R)-T[C0+1])
    return best


def square():
    for mode,start,stop,extra in [('signed',223,450,1),('positive',223,450,0),
                                     ('prefix',217,223,0),('signed',223,450,2),
                                     ('prefix',217,223,2)]:
        out = []
        minima = []
        for k in range(start,stop):
            P = support_bound(k,mode)
            r = 0 # independently find the largest allowable deficiency
            while (r+1)*(r+2) <= k:
                r += 1
            group = [(matching_slack(m,P,extra),k,m) for m in range(k-r,k)]
            out += group
            minima.append(min(group)[0])
        if mode=="prefix" and extra==2:
            assert [x for x in out if x[0]<=0]==[(-1,217,203)]
        else:
            assert min(out)[0] > 0
        report=[mode,"extra=",extra,len(out),"weakest=",min(out)]
        if stop-start<10: report.append("slacks="+str(minima))
        print(*report)
    # The inequality k/m <= 450/428 follows from t(t+1)<=k:
    # t<=21 uses k>=450; t>=22 uses t/k<=1/(t+1)<=1/23.
    m0,scale = 428,Q(450,428)
    reciprocals = [Q(1,h) for h in range(1,40) for _ in shell(h)]
    rhs = lambda q: scale*(Q(1,450)+sum(reciprocals[:q])/q)
    beta,R,c,c0 = Q(33,100),Q(3,4),Q(12,25),Q(57,100)
    eta,eta0,h = Q(1,5),Q(19,200),Q(1,5)
    margins = [beta**2-beta/m0-rhs(m0-1)]
    for cap,frac in [(c,eta),(c0,eta0),(1-c-Q(18,m0),h)]:
        q0 = -(-(frac*m0).numerator//(frac*m0).denominator)
        assert 2*q0*cap>1
        margins.append(cap**2-cap/q0-rhs(q0-1))
    margins += [1-2*beta/R-eta0-Q(1,m0),1-2*eta-c0-Q(8,m0),
                1-R-Q(11,m0)-h]
    assert min(margins)>0
    print("signed tail 7 positive exact margins; minimum",float(min(margins)))


def scheduling():
    q,B=167,222
    assert q in sieve(q) and {pow(-2,t,q) for t in range(q-1)}==set(range(1,q))
    L,H=B-1,(B-3)**2//8
    assert (L,H,q*L+H-1)==(221,5995,42901)
    assert 4*q>=3*L and 2*q>=B>=q
    assert 3*(Q(1,q)+Q(1,L))+Q(1,L)<Q(1,2)
    # Independent executable check: degree-based near-perfect pairing, 8 schedules.
    rng=Random(42803)
    groups=0
    for j,T in enumerate([q*L,q*L+121,q*L+227,q*L+1111,q*L+q,
                          4*q**2+259,2*q*L+638,q*L]):
        A=[5994,166,167,120,5993,5885,5932,0][j]
        u=T
        sizes=[]
        while u:
            s=min(u, B if j==0 else (B if rng.randrange(4)==0 else rng.randrange(1,B)))
            sizes.append(s)
            u-=s
        slots=[[] for _ in sizes]
        priority=sorted(range(len(sizes)),key=lambda a:-sizes[a])
        zero=[x for x in range(A+1,A+T+1) if x%q==0]
        first={x:[0,x] for x in zero}
        for a in zero:
            while first[a][1]%q==0:
                first[a][0]+=1; first[a][1]//=q
        def safe(a,b):
            a,b=sorted((a,b))
            s,u=first[a]; t,v=first[b]
            return s!=t or ((v-u)%q and (v+2*u)%q)
        need=max(0,len(zero)-len(sizes))
        pool=set(zero); pairs=[]
        while len(pairs)<need:
            a=min(pool)
            b=next((b for b in pool if a!=b and safe(a,b)),None)
            if b is not None:
                pool-= {a,b}; pairs.append((a,b)); continue
            free=sorted(pool)
            got=False
            for b in free[1:]:
                c=next((c for c in free[1:] if c>b and safe(b,c)),None)
                if c:
                    pool-={b,c};pairs.append((b,c));got=True;break
            if got: continue
            b=free[1]
            for i,(x,y) in enumerate(pairs):
                if not (safe(a,x) and safe(b,y)): x,y=y,x
                if safe(a,x) and safe(b,y):
                    pairs[i]=(a,x);pairs.append((b,y));pool-={a,b};break
            else: raise ArithmeticError("safe-pair augmentation")
        for i,pair in zip(priority,pairs):
            slots[i].extend(pair)
        for i,x in zip(priority[need:],sorted(pool)):
            slots[i].append(x)
        order={pow(pow(-2,-1,q),i,q):i for i in range(q-1)}
        stream=iter(sorted((x for x in range(A+1,A+T+1) if x%q),
                           key=lambda x:(order[x%q],x)))
        for i,box in enumerate(slots):
            assert sizes[i]-len(box)<=L
            box.extend(next(stream) for _ in range(sizes[i]-len(box)))
            hist=Counter((b//gcd(a,b),a//gcd(a,b)) for a,b in combinations(sorted(box),2))
            assert max(hist.values(),default=0)<=2
        assert next(stream,None) is None
        assert sorted(x for g in slots for x in g)==list(range(A+1,A+T+1))
        groups+=len(slots)
    print("scheduler independent endpoint and anti-ratio scenarios:",j+1,"schedules",groups,"classes")


def bareiss(M):
    A=[r[:] for r in M]
    s=1;prev=1
    for k in range(len(A)-1):
        if A[k][k]==0:
            u=next((u for u in range(k+1,len(A)) if A[u][k]),None)
            if u is None:return 0
            A[k],A[u]=A[u],A[k];s=-s
        p=A[k][k]
        for i in range(k+1,len(A)):
            for j in range(k+1,len(A)):
                v=A[i][j]*p-A[i][k]*A[k][j]
                assert v%prev==0
                A[i][j]=v//prev
        prev=p
    return s*A[-1][-1]


def low_four():
    vals=[]
    for i in range(1,16):
        if i==8:continue
        for j,l in combinations([x for x in range(1,16) if x!=i],2):
            if l-j==8:continue
            c=[0]*8
            for x,v in [(0,1),(i,1),(j,-1),(l,-1)]:
                c[x%8]+=v*(-1 if x>=8 else 1)
            vals.append(abs(bareiss([[(-1 if r<s else 1)*c[(r-s)%8]
                                      for s in range(8)] for r in range(8)])))
    assert len(vals)==1190 and min(vals)>0 and max(vals)==4096
    qlist=[p for p in sieve(max(vals)) if p%16==1 and any(v%p==0 for v in vals)]
    assert qlist==[17,97,113,257,337]
    out=[]; counts=[]
    for r in (1,2):
        checked=0
        for qs in combinations(qlist,r):
            for p in sieve(2*(min(qs)-2)):
                if p%8!=5:continue
                n=min(p,*qs)-2
                if p>2*n:continue
                checked+=1
                groups=defaultdict(list)
                for w in range(1,n+1):
                    groups[(pow(w,4,p),*(pow(w,16,q) for q in qs))].append(w)
                out.extend((p,qs,n,g) for g in groups.values() if len(g)>=4)
        counts.append(checked)
    assert counts==[83,99]
    assert sorted(out)==[(13,(17,),11,[2,3,10,11]),(13,(17,),11,[4,6,7,9])]
    norm_count=len(vals)
    for q in sieve(2000):
        if q%16!=9:continue
        eta=next(a for a in range(1,q) if pow(a,4,q)==q-1)
        vals=Counter((pow(eta,i,q)+pow(eta,j,q))%q for i,j in combinations(range(8),2))
        assert max(v for u,v in vals.items() if u)==1
    print("fixed C16 norm count",norm_count,
          "candidate primes",qlist,"low four label counts",counts)


def divisor_primes(x, primes):
    for p in primes:
        if p*p>x:break
        if x%p:continue
        yield p
        while x%p==0:x//=p
    if x>1:yield x


def narrow_shapes():
    cap=441**2+1
    primes=sieve(cap)
    out=set()
    for p in primes:
        if p%8!=5:continue
        i=pow(2,(p-1)//4,p)
        assert i*i%p==p-1
        for a in range(1,min(222,p),2):
            u,v=(p-a)//2,(p+a)//2
            lim=442-a
            for r in {i*a%p,(-i*a)%p}:
                for b in range(-lim+(r+lim)%p,lim+1,p):
                    if b%2==0 or abs(b)==a:continue
                    w=(p+b)//2
                    lo=max(12,u,v,w)
                    if not (w>0 and lo<=p-2):continue
                    qs=[q for q in divisor_primes(gcd(u*u+v*v,w**4+u**4),primes)
                        if q>=lo+2 and q%8==1]
                    for length in (1,2):
                        for fs in combinations(qs,length):
                            rep=(p,fs,(u,v,w),lo,min(p,*fs)-2)
                            assert max(u,v,w)-min(u,v,w)<=221
                            assert (w*w+u*u)%p==0
                            out.add(rep)
    counts=Counter(len(x[1]) for x in out)
    assert counts=={1:41,2:2} and max(m[-1] for m in out)==24419
    tail=sorted(t for t in out if t[-2]<=216 and len(t[1])==1)
    assert len(tail)==14 and sum(min(216,t[-1])-t[-2]+1 for t in tail)==403
    tail_b=sorted(t for t in out if t[-2]<=217 and len(t[1])==1)
    assert [t[:2] for t in tail_b if t[-1]>=217]==[
        (229,(313,)),(269,(38561,)),(277,(1097,)),(317,(3121,))]
    assert len(tail_b)==14 and sum(min(217,t[-1])-t[-2]+1 for t in tail_b)==407
    assert [t[:2] for t in tail]==[(29,(641,)),(37,(41,)),(53,(2417,)),(61,(113,)),
        (109,(113,)),(109,(593,)),(149,(12401,)),(157,(15937,)),(181,(16561,)),
        (197,(193,)),(229,(313,)),(269,(38561,)),(277,(1097,)),(317,(3121,))]
    exceptional=[]
    for p,(q,),clip,lo,hi in tail:
        group=defaultdict(list)
        two=(q-1)&-(q-1)
        for w in range(1,min(216,hi)+1):
            group[pow(w,4,p),pow(w,two,q)].append(w)
        fs=[xs for xs in group.values() if len(xs)>3]
        if fs: exceptional.append((p,q,fs))
        for xs in group.values():
            for a,b,c in combinations(xs,3):
                vv=[x*pow(y,-1,p*q)%(p*q) for x,y in [(a,b),(a,c),(b,c)]]
                hit=[(e,pow(z,e//2,p*q)) for z in vv
                     for e in [next(2**j for j in range(1,20) if pow(z,2**j,p*q)==1)]]
                if sorted(e for e,I in hit)==[4,8,8] and len({I for e,I in hit})==1:
                    assert set(clip)=={a,b,c}
    assert exceptional==[(197,193,[[33,68,129,164]])]
    print("exact clipping shapes, by other factors",sorted(counts.items()),
          "tail 14, 403; exceptional",exceptional)


def pi_reduce(v, n):
    # Exact division by 1-z in Z[z]/(z^n+1); return its subsequent residue.
    a=v[0]-sum(v[1:])
    if a%2:return None
    x=a//2; out=[x]
    for y in v[1:]:
        x+=y;out.append(x)
    return out


def first_bit(v,n,d):
    for _ in range(d):
        v=pi_reduce(v,n)
        assert v is not None
    return sum(v)%2


def character_mats(exponents,n):
    b=len(exponents)
    per=[0]*n;det=[0]*n
    for sigma in permutations(range(b)):
        e=sum(exponents[i][j] for i,j in enumerate(sigma))%(2*n)
        s=(-1 if e>=n else 1)
        per[e%n]+=s
        det[e%n]+=s*(-1 if sum(x>y for x,y in combinations(sigma,2))%2 else 1)
    return per,det


def rank_f2(rows):
    basis={}
    for row in rows:
        x=sum(v<<j for j,v in enumerate(row))
        while x:
            i=x.bit_length()-1
            if i not in basis:basis[i]=x;break
            x^=basis[i]
    return len(basis)


def clip_leading_layer():
    rng=Random(21640487)
    roles=[(a,b) for a in range(4) for b in range(64)]
    qrows=[(0,0),(3,24),(2,16),(1,1)] # relative to 33
    p,q,u,c=197,193,33,129
    pg,qg=c*pow(u,-1,p)%p,c*pow(u,-1,q)%q
    tab_p={pow(pg,j,p):j for j in range(4)}
    tab_q={pow(qg,j,q):j for j in range(64)}
    assert (len(tab_p),len(tab_q))==(4,64)
    assert qrows==[(tab_p[w*pow(u,-1,p)%p],tab_q[w*pow(u,-1,q)%q])
                    for w in [33,68,164,129]]
    checks=0
    for count in [3,4]:
        for _ in range(1200):
            J=rng.sample(roles,count)
            X=[[ (16*a*r+b*s)%64 for r,s in J] for a,b in qrows[:count]]
            assert all(v%8==0 for v in X[1]) and all(v%16==0 for v in X[2])
            j=[v//8 for v in X[1]]
            D=[[1]*count,[u%2 for u in j],[(u//2)%2 for u in j]]
            if count==4:D.append([v%2 for v in X[3]])
            expected=int(rank_f2(D)==count)
            correction=1 if count==3 else sum(D[-1])%2
            P,T=character_mats(X,32)
            cost=32+(count==4)
            assert first_bit(P,32,cost)==expected^correction
            assert first_bit(T,32,cost)==expected
            checks+=1
    print("independent exact local clip lead-term matrices",checks)


if __name__=="__main__":
    square();scheduling();low_four();narrow_shapes();clip_leading_layer()
