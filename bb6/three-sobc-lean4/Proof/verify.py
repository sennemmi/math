"""Replay the Lean certificates in a clean directory; no solver code needed.

Python 3.9+, Lean 4.16.0 only (Init, no Lake, no mathlib, no network).
This file handles orchestration, not inference. The kernel checks every proof.
"""
import argparse, ctypes, hashlib, json, os, pathlib, shutil, subprocess, tempfile, time

BASE = pathlib.Path(__file__).resolve().parent
REV = '128a1e6b0a82718382f9c39c79be44ff3284547c'
MODULES = 'Word Util Counter Threshold EvalBlock Return Upper Closure Machine Trace Entrance Main Tape Raw'.split()
ROWS = {
    59:  '1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD',
    73:  '1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LE---',
    348: '1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LD---',
}
AXIOMS = '[propext, Classical.choice, Quot.sound]'
# SHA-256 of the reviewed LF-normalized UTF-8 source. Do not use arbitrary
# project files as Lean input: elaborators can execute code before checking.
HASHES = [
    '5ae05add0d7b8b2060ca4aa6df5299acf9ac7f4518f96cf10c14a47c445e2f23',
    'ae70c4433e8b20b4e4227119fe4e2ede91f84fce1f4016e54fd87d52ffbdf5f1',
    'b80998b0c2670d4cc87c2e15d2d703320276233128709b53ace6ac590e67b794',
    '3cc156ac83ee97a91f0627f32313bf066dabb95b58a6214a0336dc2736688763',
    '9e8b8bf76c3db3bc009b45f2bdfc2afd8b2f9fcfc61d06d6a45b4897dd6f05b5',
    '52bb6f43548a1e6bc18dbf6be88c0ab4dae9f6c8c9fc974f193138c3f5ced32b',
    'adf49f310b356a092d785968478e78cd88b33137491298e3b0a57a65f65fef13',
    'bac851966c265d2497f6f6934367fa0af6d2806d7776a7a7803367a8534c5551',
    '5e8754fca80c1fc26c15a97876f6e67e762c5572982cda78425ba3f9057b9537',
    '80146c03ada6d4caa5a76a4da504a16e8f2c963c519de7a4dd24ef18d3a7430b',
    '8e1e4c82fa11149e036695da3b6aa46bd0eb6133bd49be2a67a584bf055087c1',
    '2e08d7528b32e37f1c299bd2d21fced4d659ce829a4e77e03040e02269979ebe',
    '639516f2cb97a00d581ab765bc1a26fd80bc54bef57c42dabe48ceb641351a28',
    '130d4310cd60c695f0eff2137b7b3ec2a276a37fde1510444a4b3c20c4ddedf5'
]


def demand(value, reason):
    if not value:
        raise ValueError(reason)


def rss(process=None):
    if os.name != 'nt':
        import resource
        who = resource.RUSAGE_SELF if process is None else resource.RUSAGE_CHILDREN
        import sys
        return resource.getrusage(who).ru_maxrss * (1 if sys.platform == 'darwin' else 1024)
    from ctypes import wintypes as w
    class Counters(ctypes.Structure):
        _fields_ = [('cb', w.DWORD), ('faults', w.DWORD), ('peak', ctypes.c_size_t),
                    ('rest', ctypes.c_size_t * 7)]
    mem = Counters()
    mem.cb = ctypes.sizeof(mem)
    handle = w.HANDLE(-1 if process is None else int(process._handle))
    get = ctypes.WinDLL('psapi', use_last_error=True).GetProcessMemoryInfo
    get.argtypes = (w.HANDLE, ctypes.POINTER(Counters), w.DWORD)
    get.restype = w.BOOL
    if not get(handle, ctypes.byref(mem), mem.cb):
        raise ctypes.WinError(ctypes.get_last_error())
    return mem.peak


def replay(exe, snapshot=None):
    if snapshot is not None:
        demand(hashlib.sha256(snapshot.read_bytes().replace(b'\r\n',b'\n')).hexdigest() ==
               '7f61ecb4e75fc8f5a9daf2047dbf10c3c5cf1b9226fecf5cec9d4f4659728dca',
               'BB(6) input snapshot SHA-256 differs from the frozen 515 list')
        lines = [s.strip() for s in snapshot.read_text(encoding='utf-8-sig').splitlines() if s.strip()]
        demand(len(lines) == 515, 'This release targets the 515-row snapshot only.')
        for j, code in ROWS.items():
            demand(lines[j-1] == code, f'row {j} differs')
    lean = pathlib.Path(exe).resolve()
    demand(lean.is_file(), 'Provide --lean /path/to/lean (release v4.16.0)')
    env = {k:v for k,v in os.environ.items() if not k.upper().startswith('LEAN')}
    env['LEAN_PATH'] = '.'
    start = time.monotonic()
    peak, passes = 0, []
    with tempfile.TemporaryDirectory(prefix='bb6-verify-') as wd:
        demand(len(MODULES)==len(HASHES), 'bad manifest')
        for mod, digest in zip(MODULES, HASHES):
            raw = (BASE/(mod+'.lean')).read_bytes().replace(b'\r\n', b'\n')
            demand(hashlib.sha256(raw).hexdigest()==digest, f'{mod}.lean: source changed')
            (pathlib.Path(wd)/(mod+'.lean')).write_bytes(raw)
        got = subprocess.check_output([str(lean), '--githash'], cwd=wd, env=env).decode('ascii').strip()
        demand(got==REV, f'Expected Lean 4.16.0 ({REV}), got {got}')
        for mod in MODULES:
            cmd = [str(lean), '-t','0','-j','1','-M','370','-o',mod+'.olean',mod+'.lean']
            with subprocess.Popen(cmd, cwd=wd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as p:
                out = p.communicate()[0].decode('utf-8',errors='replace').replace('\r','')
                demand(p.returncode==0, f'{mod}: exit {p.returncode}\n{out[:2000]}')
                peak = max(peak, rss(p))
            expected = {
                'Closure':['BB.closure'],
                'Main':['BB.row'+str(j) for j in ROWS],
                'Raw':['BB.Spec.bb6_'+str(j) for j in ROWS],
            }.get(mod,[])
            demand(out.strip().splitlines()==[f"'{n}' depends on axioms: {AXIOMS}" for n in expected],
                   f'{mod}: unexpected diagnostic or axiom set:\n{out[:2000]}')
            passes.append(mod)
    total = rss() + peak
    demand(total < 500_000_000, f'RSS exceeded budget: {total}')
    return dict(lean=REV, modules=passes, peak_lean_bytes=peak, peak_with_wrapper_bytes=total,
                seconds=round(time.monotonic()-start,3), axioms=AXIOMS,
                validated=[dict(row=j,machine=code,verdict='nonhalting',theorem='BB.Spec.bb6_'+str(j))
                           for j,code in ROWS.items()])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    local = BASE.parent/'toolchain'/'lean-4.16.0-windows'/'bin'/'lean.exe'
    parser.add_argument('--lean',default=str(local) if local.exists() else shutil.which('lean') or '')
    parser.add_argument('--snapshot',type=pathlib.Path)
    parser.add_argument('--out',type=pathlib.Path)
    args = parser.parse_args()
    summary = json.dumps(replay(args.lean,args.snapshot),indent=2)
    if args.out:
        args.out.write_text(summary+'\n',encoding='utf-8')
    print(summary)