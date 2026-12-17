"""Independent fresh Lean 4.16.0 replay. No downloaded binaries, no Mathlib."""
from pathlib import Path
import argparse, hashlib, json, os, re, shutil, subprocess, sys, tempfile, time
HERE = Path(__file__).resolve().parent
TM = '1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB'
OLD = '1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA'
REFERENCE = 'https://raw.githubusercontent.com/hugolikesC/BB6-research/81a9433745c34448fa9b9a43345f40bcca8596b5/teams/D/'
ARCHIVE = 'https://wiki.bbchallenge.org/w/images/0/07/BB6_holdouts_515.txt'
DIGEST = '7f61ecb4e75fc8f5a9daf2047dbf10c3c5cf1b9226fecf5cec9d4f4659728dca'
LIB = {'Safe400':'d1a2d0c318292c63a03ca186db99a23e20b95841c977e5e96bc43529cfe34019',
       'Potential400':'30b438bae0826acd3d3db1c56cc2f2fbdd987c4488ffff0c600b86a3273a1c3a',
       'Audit400':'60732a4c178465e52cba0befd9954aa1e0f03bce30461367fbf3864fdb285d4e'}
BUDGET = 1_500_000_000
def must(ok, msg):
    if not ok:
        raise RuntimeError(msg)

def sha(b):
    return hashlib.sha256(b).hexdigest()

def read_pinned(path,url,digest,fetch):
    if not path.is_file():
        must(fetch, 'Missing dependency: '+str(path)+' (use --fetch)')
        import urllib.request
        with urllib.request.urlopen(url,timeout=60) as stream:
            raw = stream.read(200000)
        must(sha(raw)==digest, 'Digest mismatch from '+url)
        path.parent.mkdir(exist_ok=True, parents=True)
        with path.open('xb') as f:
            f.write(raw)
    raw = path.read_bytes()
    must(sha(raw)==digest, 'Unexpected file: '+str(path))
    return raw.decode('utf-8-sig')

def read_sources(opts):
    p = opts.snapshot or HERE.parent/'nov515.txt'
    if not p.exists() and not opts.snapshot:
        p = HERE/'upstream'/'nov515.txt'
    tables = [x.strip() for x in read_pinned(p,ARCHIVE,DIGEST,opts.fetch).splitlines() if x.strip()]
    must(len(tables)==len(set(tables))==515 and tables[125]==TM and tables[399]==OLD, 'table identity')
    sources = {}
    for mod, digest in LIB.items():
        name = mod+'.lean'
        s = read_pinned(HERE/'upstream'/name,REFERENCE+name,digest,opts.fetch)
        if mod=='Safe400':
            must(s.startswith('import Std\n'),'unexpected upstream header')
            s = s.replace('import Std\n','import Init\n',1)
        sources[mod] = s
    for mod in ['EntryChunks','Raw126']:
        sources[mod] = (HERE/(mod+'.lean')).read_text(encoding='utf8')
    seen = {'Init'}
    for mod, s in sources.items():
        must(not re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|extern|run_cmd|elab|macro|opaque)\b|#eval',s),mod+' forbidden construct')
        must(set(re.findall(r'^import (\S+)',s,re.M)).issubset(seen),mod+' import outside verified set')
        seen.add(mod)
    return sources

def prefix():
    # This independent raw simulator is a diagnostic, not a proof premise.
    row = TM.split('_')
    state = head = 0
    ones = set()
    for t in range(230):
        j = 3 * int(head in ones)
        x,d,s = row[state][j:j+3]
        must(x!='-', 'unexpected early halt')
        if x=='1': ones.add(head)
        else: ones.discard(head)
        state = ord(s)-65
        head += 1 if d=='R' else -1
    bits = ''.join('1' if k in ones else '0' for k in range(head+1,max(ones)+1))
    must(state==1 and head==-6 and min(ones)>head and bits=='01'*4+'0111'*2+'0101','raw checkpoint')
    return dict(steps=230,state='B',at=head,right_bits=bits,symbols_one=len(ones))
def win_peak(p):
    import ctypes
    from ctypes import wintypes as w
    class Counters(ctypes.Structure):
        _fields_=[("size",w.DWORD),("faults",w.DWORD),("peak",ctypes.c_size_t),
                  ("rest",ctypes.c_size_t*7)]
    info=Counters()
    info.size=ctypes.sizeof(info)
    ok=ctypes.windll.psapi.GetProcessMemoryInfo(w.HANDLE(int(p._handle)),
                  ctypes.byref(info), ctypes.sizeof(info))
    if not ok:
        raise OSError("GetProcessMemoryInfo")
    return info.peak

def process(cmd, folder, note, data=None, expected=0):
    env=dict(os.environ)
    env['LEAN_PATH']=str(folder)
    t=time.monotonic()
    mem=0
    with tempfile.TemporaryFile() as trace:
        p=subprocess.Popen(cmd,cwd=folder,env=env,stdin=subprocess.PIPE if data else subprocess.DEVNULL,
                           stdout=trace,stderr=subprocess.STDOUT)
        if data:
            p.stdin.write(data.encode("ascii"))
            p.stdin.close()
        while p.poll() is None:
            if os.name=='nt':
                mem=max(mem,win_peak(p))
            elif sys.platform.startswith('linux'):
                try:
                    mem=max(mem,int(Path('/proc',str(p.pid),'statm').read_text().split()[1])*os.sysconf('SC_PAGE_SIZE'))
                except (OSError,IndexError):
                    pass
            if mem > BUDGET:
                p.kill()
                p.wait()
                raise MemoryError(note)
            time.sleep(.025)
        if os.name=='nt':
            mem=max(mem,win_peak(p))
        else:
            import resource
            mem=max(mem,resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss*
                    (1 if sys.platform=='darwin' else 1024))
        trace.seek(0)
        out=trace.read().decode('utf8','replace').strip()
    must(mem < BUDGET,note+" memory exceeded")
    must(p.returncode == expected,note+" rc="+str(p.returncode)+"\n"+out[:700])
    e={'process':note,'seconds':round(time.monotonic()-t,4),'rss_upper_bytes':mem,'returncode':p.returncode}
    print(note, e['seconds'],mem, flush=True)
    return e,out

def lookup_lean(given):
    if given:
        return str(Path(given).resolve())
    tool=HERE.parents[2]/'toolchain'/'lean-4.16.0-windows'/'bin'/'lean.exe'
    if tool.exists():
        return str(tool.resolve())
    return shutil.which('lean') or 'lean'


MUTATIONS = [
 ('start','EntryChunks','def fromB := R B','def fromB := R A'),
 ('checkpoint','EntryChunks','q230 := L C blank','q230 := L D blank'),
 ('valuation','EntryChunks','⟨1, d z, 3, rfl','⟨1, d z, 2, rfl'),
 ('renaming','Raw126','| 0 => B | 1 => C','| 0 => C | 1 => C'),
 ('input','Raw126','def machine := "'+TM+'"','def machine := "'+TM.replace('1RB','1LB')+'"'),
 ('conclusion','Raw126','(after "'+TM+'" n)','(after "'+TM.replace('0RF','1RF')+'" n)'),
 ('blank','Raw126','⟨0,0,fun _ => false⟩','⟨0,0,fun _ => true⟩')
]

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--lean')
    parser.add_argument('--snapshot',type=Path)
    parser.add_argument('--fetch',action='store_true',help='fetch missing pinned public sources and snapshot')
    parser.add_argument('--out',type=Path)
    parser.add_argument('--tamper',action='store_true')
    opts = parser.parse_args()
    sources = read_sources(opts)
    result = dict(machine=TM,snapshot_sha256=DIGEST,line=126,verdict='nonhalting',prefix=prefix(),
                  theorem='Fellow.Spec.bb6_126',upstream_sha256=LIB,upstream=REFERENCE,
                  source_sha256={m:sha(s.encode()) for m,s in sources.items()})
    lean = lookup_lean(opts.lean)
    ver = subprocess.check_output([lean,'--version'],text=True).strip()
    must('version 4.16.0,' in ver,ver)
    result['lean'] = ver
    rows=[]
    start = time.monotonic()
    cmd=[lean,'-j1','-M1300','-DwarningAsError=true']
    with tempfile.TemporaryDirectory(prefix='bb126-') as dir:
        folder=Path(dir)
        for mod,s in sources.items():
            name=mod+'.lean'
            (folder/name).write_bytes(s.encode())
            ev,out=process(cmd+['-o',mod+'.olean',name],folder,mod)
            rows.append(ev)
            must('sorryAx' not in out and 'error:' not in out,mod+' diagnostics')
            if mod=='Raw126':
                h = re.search(r"'Fellow\.Spec\.bb6_126' depends on axioms: \[([^\]]*)\]",out)
                must(h and set(h[1].split(', ')) <= {'propext','Classical.choice','Quot.sound'},out[:500])
                result['axioms']=h[1].split(', ')
                print(out,flush=True)
        if opts.tamper:
            for note,mod,old,new in MUTATIONS:
                must(sources[mod].count(old)==1,'mutation landmark '+note)
                (folder/'Tampered.lean').write_bytes(sources[mod].replace(old,new,1).encode())
                ev,out=process(cmd+['Tampered.lean'],folder,'reject '+note,expected=1)
                errs=[line for line in out.splitlines() if 'error:' in line]
                must(errs and all(x not in out.lower() for x in ['unknown module','timeout','out of memory',
                       'deep recursion','stack overflow','unknown identifier','unexpected token','failed to synthesize']),out[:400])
                ev['error']=errs[0][:180]
                rows.append(ev)
    result.update(events=rows,negative_rejections=len(rows)-len(sources),
                  peak_rss_bytes=max(e['rss_upper_bytes'] for e in rows),
                  seconds=round(time.monotonic()-start,3))
    if opts.out:
        opts.out.write_bytes((json.dumps(result,indent=2,ensure_ascii=False)+'\n').encode())
    print('OK: #126 never halts; modules',len(sources),'rejected',result['negative_rejections'],
          'peak (B)',result['peak_rss_bytes'],'time',result['seconds'])
if __name__=='__main__': main()
