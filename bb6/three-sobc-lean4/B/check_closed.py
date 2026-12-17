"""Independent TRIO evidence checks. No imports from the solver or Proof/verify.py.
The Python pass checks raw local contracts and the exact entrance tape, not
an infinite trajectory. Use --tamper for fresh Lean replay and negative tests.
"""
import argparse, hashlib, os, re, shutil, subprocess, tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PROOF = ROOT / 'Proof'
ROWS = {
    59: ('1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD', 'ABCDEF', 1, 882, '10101010101011111'),
    73: ('1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LE---', 'FEABCD', -1, 5515, '11010101010101010101010110010101000'),
    348: ('1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LD---', 'FDEABC', -1, 1123, '1010101010101011111'),
}
# The portions outside the words are never inspected. ^ and ! instead
# specify blank rays on the left and on the right, respectively.
RULES = [
    ('Q0', 'D1', 1),
    ('Q10', '100010Q', 10),
    ('Q11', '101010Q', 12),
    ('Q1!', 'E0!', 15),
    ('Q10!', 'D000!', 39),
    ('Q11!', 'D0000!', 83),
    ('100010D', 'D01', 6),
    ('101010D', 'D00', 8),
    ('100010E', '10F0', 4),
    ('101010E', 'E00', 8),
    ('1000101E', '10Q10', 8),
    ('1010101E', '1E00', 8),
    ('1000101E0', '1E011', 26),
    ('1010101E0', '1E000', 8),
    ('100010F0', '10010Q10', 4),
    ('10010D', '1E1', 4),
    ('101010F0', '10110Q10', 4),
    ('1010F0', '110Q10', 4),
    ('110D', 'Q1', 2),
    ('10D', '1E', 1),
    ('1000D0', '10F0', 2),
    ('1010D0', 'E00', 6),
    ('10001E', 'D01', 5),
    ('10101E', 'D00', 7),
    ('^10F0', '^10Q10', 4),
    ('^D', '^Q1', 4),
    ('^1E', '^Q0', 1),
]


def check(ok, why):
    if not ok:
        raise ValueError(why)


def walk(text, state, x, cells, count, lo=None, hi=None):
    """Literal text, unrenamed states, physical integer coordinates."""
    rows = text.split('_')
    for step in range(count):
        check((lo is None or x >= lo) and (hi is None or x < hi),
              ('unknown context read', step, state, x))
        k = 3 * int(x in cells)
        op = rows[ord(state)-65][k:k+3]
        check(op != '---', ('halt', step))
        write, move, state = op
        (cells.add if write == '1' else cells.discard)(x)
        x += 1 if move == 'R' else -1
    return state, x, cells


def unpack(word, names):
    left, control, right = re.fullmatch(r'\^?([01]*)([QDEF])([01]*)!?', word).groups()
    bits = (left + '1'*'DEF'.index(control) if control in 'DEF' else left)
    bits += ''.join(c + '11' for c in right)
    if word.endswith('!'):
        bits += '1'
    return bits, names['QDEF'.index(control)+2], len(left) - (control != 'Q')


def local(text, names, direction, src, dst, steps):
    bits, state, x = unpack(src, names)
    goal, target, y = unpack(dst, names)
    low = None if src.startswith('^') else 0
    high = None if src.endswith('!') else len(bits)
    shift = len(bits) - len(goal) if low is None else 0
    check(high is None or len(goal)+shift == high, (src, 'unmatched right ray'))
    if direction < 0:
        low, high = (1-high if high is not None else None,
                     1-low if low is not None else None)
    a = {direction * j for j,v in enumerate(bits) if v == '1'}
    b = {direction * (j+shift) for j,v in enumerate(goal) if v == '1'}
    got = walk(text, state, direction*x, a, steps, low, high)
    check(got == (target, direction*(y+shift), b), ('bad contract', src, dst, got))


def counter(u):
    if len(u) < 3:
        return {'0':(2,''), '1':(1,''), '00':(6,'1'), '10':(5,'1'),
                '01':(14,'11'), '11':(13,'11')}[u]
    h, b = counter(u[2:])
    return 2*h - int(u[0]), str(int(u[1] == u[2])) + b


def threshold(b):
    if not b:
        return 6
    j = b.index('1')
    t = threshold(b[j+1:])
    check(j < t, 'entry threshold undefined')
    return (t-j) << (j+1)


def run():
    rows = (ROOT/'data'/'bb6.txt').read_text(encoding='utf-8-sig').splitlines()
    for nr, (text, names, direction, steps, word) in ROWS.items():
        check(rows[nr-1].strip() == text, ('official list mismatch',nr))
        state, x, cells = walk(text, 'A', 0, set(), steps)
        bits, target, _ = unpack('^Q' + word + '!', names)
        check(state == target and cells == {x+direction*j for j,v in enumerate(bits) if v=='1'},
              ('entry mismatch', nr))
        k = 0
        while word[2*k:2*k+2] == '10':
            k += 1
        check(word[2*k:2*k+2] == '11', 'missing delimiter')
        h,b = counter(word[2*k+2:])
        a = k+h-1
        t = threshold(b)
        check(a>=1 and b.endswith('1') and t < a+(4<<len(b)), 'invariant entry failed')
        for rule in RULES:
            local(text, names, direction, *rule)
        print(f'#{nr}: {steps} literal steps, x={x}, state={state}, ones={len(cells)}, '
              f'counter={h}, X({a},{b}), t={t}, {len(RULES)} local contracts passed.')


MODULES = 'Word Util Counter Threshold EvalBlock Return Upper Closure Machine Trace Entrance Main Tape Raw'.split()


def tamper(lean):
    """Rebuild only from source. No reuse of .olean or delegated checker."""
    bundled = ROOT / 'toolchain' / 'lean-4.16.0-windows' / 'bin' / 'lean.exe'
    executable = (lean or shutil.which('lean') or (str(bundled) if bundled.is_file() else None))
    if not executable:
        raise RuntimeError('For the optional mutation test supply --lean /path/to/lean')
    executable = str(Path(executable).resolve())
    source = {m:(PROOF/(m+'.lean')).read_text(encoding='utf-8-sig') for m in MODULES}
    # Pin these reviewed, LF-normalized modules before invoking a compiler.
    hashes = {
        "Main": "11017efa7b03e17aacd60951ad404e422e8cf30daee7d4830f83dda5190561a6",
        "Trace": "7edc088fe1505730eda8a4763d27ecfc615f4deabf8f73729c3d58a886491cc5",
        "Closure": "f1841dc81f818f833e08d3cd11981427223d0c11441ad90352035d3a4a0297c7",
        "Machine": "87a3920de5ffa2de40482f669c378eff5d552ab7bd5239b6a2f6b5d08387a347",
        "Util": "7ac3c2fcf3369ed9cb7bde7c76a521b846cc2bf5630210a00c43ef7e99cb0021",
        "Threshold": "21a58c5e9b2aee6e3e56f0ae8a91e590905402bca9f07a447c312670be049936",
        "Upper": "392a38967b02c0cb6e3ec1a90784cf585e82c2f5e14715998245d57463f9cade",
        "Entrance": "96f36e9a1ee6f2a7e1ac027006581d9a8d27f4d0c9ba44aefdcdd614f9f14ced",
        "Tape": "a5c2695090a412487599130f7e6f1843df93030c7f9c4038e70683bab4d562b8",
        "Counter": "128decc49d30c710d6a780394d0093104fcdbcfd49c23bf968d4bf7d106ee795",
        "Raw": "64d21a78bcc8eacbd1017eee84c36f17d837916b5298f9d9950cef8e7457cbe5",
        "EvalBlock": "d2672ac9ab826ee92428b8a7e9cac841588f034805a35184b4279cd1e7fc22b0",
        "Return": "24282f090498b80d1464f4ffee4ece7c54c8f7dbf94ce8d22f5a8ab237ed1afa",
        "Word": "803a71786737c962af2b7ce48ed54671b78cc66a24298499e3f935c39a5c85ce"
    }
    for m,txt in source.items():
        check(hashlib.sha256(txt.rstrip().encode()).hexdigest()==hashes[m], ('source changed',m))
    for nr,(tm,*_) in ROWS.items():
        check(f'(after "{tm}" n).state < 6 :=' in source['Raw'], ('wrong target',nr))
    with tempfile.TemporaryDirectory(prefix='verify_trio_',dir=ROOT) as d:
        env = {k:v for k,v in os.environ.items() if not k.upper().startswith('LEAN')}
        env['LEAN_PATH'] = '.'
        check(subprocess.check_output([executable,'--githash'],cwd=d,env=env).strip()==b'128a1e6b0a82718382f9c39c79be44ff3284547c','expected Lean v4.16.0')
        def invoke(*args, content=None):
            return subprocess.run([executable, '-j', '1', '-M', '370', '-t', '0',
                                   '-DwarningAsError=true', *args],
                                  cwd=d, env=env,
                                  input=content, encoding='utf-8', errors='replace',
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  timeout=180)
        digest = hashlib.sha256()
        for m,txt in source.items():
            txt = txt.rstrip()+'\n'
            digest.update(m.encode()+b'\0'+txt.encode())
            (Path(d)/(m+'.lean')).write_text(txt, encoding='utf-8')
            p = invoke('-o',m+'.olean',m+'.lean')
            check(p.returncode==0 and 'sorry' not in p.stdout, (m, p.stdout[:1500]))
            if m == 'Raw':
                for nr in ROWS:
                    line = f"'BB.Spec.bb6_{nr}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                    check(line in p.stdout, ('axioms', p.stdout))
        print('Positive replay OK, normalised source SHA-256:',digest.hexdigest(),flush=True)
        negatives = [
            ('Tape','1RB---','0RB---',"tactic 'rfl' failed"),
            ('Trace','run .r59 460 blankStart','run .r59 459 blankStart','unsolved goals'),
            ('Entrance','Sat u73 129024','Sat u73 129023','type mismatch'),
            ('Raw','1RB0LE','1LB0LE','type mismatch')]
        for m, original, bad, error in negatives:
            check(original in source[m], ('missing mutation target',m))
            p = invoke('--stdin',content=source[m].replace(original,bad,1))
            check(p.returncode==1 and 'error:' in p.stdout and error in p.stdout,
                  ('failed negative control', m, p.returncode, p.stdout[:800]))
            print(f'Rejected {m} mutation: {original} => {bad}',flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tamper', action='store_true',help='fresh full Lean replay plus 4 negative controls')
    parser.add_argument('--lean', help='explicit path to Lean v4.16.0 executable')
    opts = parser.parse_args()
    run()
    if opts.tamper:
        tamper(opts.lean)
    else:
        print('Finite checks only. Run Proof/verify.py for the universal claims.')
