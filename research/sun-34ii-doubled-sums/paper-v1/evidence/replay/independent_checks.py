"""Independent spot tests: mutate universal proofs in memory; verify local four-element lemmas
by exhaustive distinct assignments. No scientific libraries or Lean are used."""
import json,itertools,io,contextlib,runpy,sys,hashlib
from pathlib import Path
from unittest.mock import patch
D=Path(__file__).resolve().parent; k=D/'check_certificate.py'
def check_mutations(pref):
    original=json.loads((D/(pref+'_integer_proof.json')).read_text(encoding='utf8'))
    def root(p):p['rootw'][0][0]+=1
    def drop(p):p['nodes'][0]['edges'].pop()
    def wrongperm(p):r=p['nodes'][0];r['perm'][0]=r['perm'][1]
    def falseleaf(p):v=next(r for r in p['nodes'] if 'dup' in r);v['dup'][2]=v['dup'][1]
    msgs=[]
    for f in [root,drop,wrongperm,falseleaf]:
        p=json.loads(json.dumps(original));f(p)
        with patch.object(Path,'read_text',return_value=json.dumps(p)),patch.object(sys,'argv',['checker','dummy.json']):
            try:runpy.run_path(str(k),run_name='__main__')
            except AssertionError:msgs.append(f.__name__+': rejected')
            else:raise AssertionError('tamper accepted')
    return msgs
def ex4():
    result={}
    for name,add in [('C4',lambda a,b:(a+b)%4),('V4',lambda a,b:a^b)]:
        ne=0
        for n in range(1,5):
            for S in itertools.combinations(range(4),n):
                for B in itertools.combinations_with_replacement(range(4),n):
                    ok=any(len({add(a,b) for a,b in zip(S,arr)})==n for arr in set(itertools.permutations(B)))
                    if n==1 or n==3:assert ok
                    if n==2 and S[1]!=S[0] and add(S[0],S[0])!=add(S[1],S[1]):assert ok
                    if n==2 and B[0]==B[1]:assert ok
                    if n==4 and B[0]==B[1] and B[2]==B[3] and add(B[0],B[0])==add(B[2],B[2]):assert ok
                    ne+=1
        result[name]=ne
    return result
res={'n4_tamper':check_mutations('n4'),'primitive_fiber_checks':ex4()}
(D/'independent_checks.json').write_text(json.dumps(res,indent=2));print(res)
