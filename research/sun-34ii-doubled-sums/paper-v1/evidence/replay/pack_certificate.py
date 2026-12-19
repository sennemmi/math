"""Re-encode the universal finite branching tree with integer linear-combination witnesses.
Output is consumed by a separate checker that does no HNF/reduction/search."""
import json,itertools,math,argparse
from pathlib import Path
D=Path(__file__).resolve().parent
P=argparse.ArgumentParser();P.add_argument('prefix',nargs='?',default='n4');q=P.parse_args().prefix
source=json.loads((D/(q+'_certificate.json')).read_text());n=source['n'];d=2*n-2;nodes=source['nodes']
pairs=list(itertools.combinations(range(n),2));perms=list(itertools.permutations(range(n)))
def edge(i,j,layer):
    e=[0]*d
    if i:e[layer*(n-1)+i-1]+=1
    if j:e[layer*(n-1)+j-1]-=1
    return e
def equation(kind,p,i,j):
    return [ ((1+kind)*x+(2-kind)*y) for x,y in zip(edge(i,j,0),edge(p[i],p[j],1))]
def eg(a,b):
    # Bézout coefficients, with positive gcd.
    x0,y0,x1,y1=1,0,0,1
    while b:
        k=a//b;a,b=b,a-k*b;x0,x1=x1,x0-k*x1;y0,y1=y1,y0-k*y1
    return (a,x0,y0) if a>=0 else (-a,-x0,-y0)
def combopers(source,targets):
    m=len(source);D0=len(source[0])
    rows=[list(v)+[int(i==j) for j in range(m)] for i,v in enumerate(source)];piv=[];at=0
    for j in range(D0):
        i=next((i for i in range(at,m) if rows[i][j]),None)
        if i is None:continue
        rows[i],rows[at]=rows[at],rows[i]
        for t in range(at+1,m):
            if not rows[t][j]:continue
            a,b=rows[at][j],rows[t][j];g,u,v=eg(a,b);a0,b0=rows[at],rows[t]
            rows[at]=[u*x+v*y for x,y in zip(a0,b0)]
            rows[t]=[-(b//g)*x+(a//g)*y for x,y in zip(a0,b0)]
        piv.append(j);at+=1
    ans=[]
    for t in targets:
        tar=list(t);co=[0]*m
        for row,j in zip(rows,piv):
            z,rem=divmod(tar[j],row[j]);assert not rem
            tar=[x-z*y for x,y in zip(tar,row[:D0])];co=[x+z*y for x,y in zip(co,row[D0:])]
        assert not any(tar);assert [sum(c*r[j] for c,r in zip(co,source)) for j in range(D0)]==list(t)
        ans.append(co)
    return ans
out=[]
for M,typ,arg,*rest in nodes:
    if typ=='duplicate':
        side,idx=divmod(arg,len(pairs));i,j=pairs[idx]
        out.append({'L':M,'dup':[side,i,j],'w':combopers(M,[edge(i,j,side)])[0]})
    else:
        s,t=divmod(arg,len(perms));perm=perms[t];children=rest[0];edges=[]
        for (i,j),c in zip(pairs,children):
            eq=equation(s,perm,i,j)
            edges.append([c,combopers(M+[eq],nodes[c][0])])
        out.append({'L':M,'orient':s,'perm':perm,'edges':edges})
e=equation(0,tuple(range(n)),0,1)
output=dict(n=n,rootw=combopers([e],nodes[0][0]),nodes=out)
file=D/(q+'_integer_proof.json');file.write_text(json.dumps(output,separators=(',',':')),encoding='utf8');print(len(out),file.stat().st_size)
