#!/usr/bin/env python3
"""Validate the actual final clean Colab transcript and create its receipt.
This does not start Lean, and writes no report for a failed/missing build.
"""
import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

HERE=Path(__file__).resolve().parent
PAPER=HERE.parents[1]
ROOT=PAPER.parent
OLD='8c7a001'
TARGET='SevenEightComplete'
THEOREM='SunDistinctPowers.distinct_powers_eight_arbitrary'
ALLOWED=('propext','Classical.choice','Quot.sound')

def readlog(path):
    b=path.read_bytes()
    if b.startswith((b'\xff\xfe',b'\xfe\xff')):
        t=b.decode('utf-16')
    else:
        t=b.decode('utf-8-sig')
    return re.sub(r'^\s*\| ?','',t,flags=re.M).replace('\r','')

def proof_signature(t):
    ls=t.splitlines()
    indices=[i for i,line in enumerate(ls) if line.startswith(THEOREM+'.{') or line.startswith(THEOREM+' ')]
    assert len(indices)==1,'missing or ambiguous theorem #check'
    i=indices[0];j=i+1
    while j<len(ls) and ls[j].startswith((' ','\t')) and ls[j].strip():
        j+=1
    actual='\n'.join(ls[i:j])
    assert all(k in actual for k in ('[Group G]', '2 ≤ orderOf g', 'orderOf g ≤ 9', 'Fin 8',
                                    'Function.Injective', '∃ σ')),actual
    assert not any(k in actual for k in ('MixedFinite','hMP','hL')),actual
    return actual


def closure(module):
    queue=[module]; paths=set()
    while queue:
        n=queue.pop()
        rel=Path(n.replace('.','/')+'.lean')
        f=next((p/rel for p in (HERE,HERE.parent,PAPER) if (p/rel).is_file()),None)
        if not f or f in paths:
            continue
        paths.add(f)
        for inc in re.findall(r'^[ \t]*(?:public[ \t]+)?import[ \t]+([^\n]+)',
                              code(f.read_text(encoding='utf-8')),re.M):
            queue.extend(n for n in inc.split() if n not in {'all','private','public'} and
                         re.fullmatch(r'[A-Za-z0-9_.]+',n))
    return paths

def code(s):
    out=[]; i=0; depth=0
    while i<len(s):
        if s.startswith('/-',i):
            depth+=1;i+=2;out.append(' ')
        elif depth and s.startswith('-/',i):
            depth-=1;i+=2;out.append(' ')
        elif depth:
            if s[i]=='\n':
                out.append('\n')
            i+=1
        elif s.startswith('--',i):
            e=s.find('\n',i);i=len(s) if e<0 else e
        elif s[i]=='"':
            out.append(' ');i+=1
            while i<len(s):
                if s[i]=='\\':
                    i+=2
                elif s[i]=='"':
                    i+=1;break
                else:
                    i+=1
        else:
            out.append(s[i]);i+=1
    return ''.join(out)

def git(*args):
    return subprocess.check_output(['git','-C',str(ROOT),*args])

def main():
    if not __debug__:
        raise RuntimeError("Run without Python optimization so all receipt checks remain enabled")
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('log',type=Path)
    p.add_argument('--out',type=Path)
    p.add_argument('--receipt-date',help='Override generated UTC timestamp when replaying')
    x=p.parse_args()
    t=readlog(x.log)
    assert 'jobs=6' in t and 'clean=1' in t, 'not a six-worker clean transcript'
    assert re.findall(r'^EXIT_CODE=(\d+)\s*$',t,re.M)==['0'], 'missing or nonzero detached exit code'
    final_pass=re.search(rf'^\[PASS\s+\d+/\d+\]\s+{TARGET}\b.*$',t,re.M)
    assert final_pass, 'final module did not PASS'
    checked_statement=proof_signature(t)
    assert not re.search(r'^\[FAIL\]',t,re.M), 'a module failed'
    su=re.findall(r'=== SUMMARY: (\d+)/(\d+) passed, (\d+) rebuilt, (\d+) failed, wall=([\d.]+)s ===',t)
    assert len(su)==1,'unexpected number of complete build summaries'
    n,total,fresh,failed,wall=su[0]
    assert n==total==fresh and failed=='0','not a complete fresh build'
    hits=re.findall(r"'"+re.escape(THEOREM)+r"' depends on axioms:\s*\[([^\]]*)\]",t)
    assert len(hits)==1,'missing or ambiguous final axiom report'
    actual=tuple(q.strip() for q in hits[0].split(','))
    assert len(actual)==len(ALLOWED) and set(actual)==set(ALLOWED),'unexpected axioms: '+str(actual)
    axiom_line='['+', '.join(actual)+']'
    frozen=[a.split()[0]+'.lean' for a in (PAPER/'MAIN_CHAIN_SHA256.txt').read_text().splitlines()[1:] if a.strip()]
    assert len(set(frozen))==23
    for name in frozen:
        f=PAPER/name
        raw=git('show',OLD+':'+f.relative_to(ROOT).as_posix())
        assert raw==f.read_bytes(),f'{name} differs from the frozen Git bytes'
    paths=closure(TARGET)
    local_n=sum(f.parent==HERE for f in paths)
    ext_n=sum(f.parent==HERE.parent for f in paths)
    main_n=sum(f.parent==PAPER for f in paths)
    assert local_n==int(total),('source closure and build module totals differ',local_n,total)
    assert local_n+ext_n+main_n==len(paths)
    for f in paths:
        bad=re.search(r'(?<![A-Za-z0-9_])(sorry|admit|native_decide|axiom)(?![A-Za-z0-9_])',code(f.read_text()))
        assert not bad,(str(f),bad.group(0))
    rawsha=sha256(x.log.read_bytes()).hexdigest()
    now=x.receipt_date or datetime.now(timezone.utc).strftime('%Y-%m-%d %H:%M UTC')
    stats={}
    for m,d,roots,nodes in json.loads((HERE/'r78_sound_scalar.json').read_text()):
        c=stats.setdefault(m,[0,0,0,0])
        for i,v in enumerate((1,len(roots),len(nodes),sum(len(a[3]) for a in nodes))):
            c[i]+=v
    statrows='\n'.join(f'| {m} | '+ ' | '.join(str(v) for v in stats[m])+' |' for m in sorted(stats))
    summary=f'{n}/{total} passed, {fresh} rebuilt, {failed} failed, wall={wall}s'
    times=re.findall(r'^\[PASS\s+\d+/\d+\]\s+(\w+)\s+\(([\d.]+)s\)',t,re.M)
    assert len(times)==int(total),'missing clean PASS timings'
    worst,seconds=max(times,key=lambda q:float(q[1]))
    pk=[a for a in times if a[0].startswith('r78_sound_packcert_')]
    pk_text=(f'{len(pk)} 个打包数值模块；最慢 `{max(pk,key=lambda q:float(q[1]))[0]}`（'
             f'{max(float(v) for _,v in pk):.1f} 秒）。' if pk else '该构建没有打包数值模块。')
    md=f"""# 任意群 n = 8：完整 Lean 验收回执

- 时间：{now}
- 环境：Windows 原 Colab 包装器，`lean-cpu`，Lean `v4.33.1`；
  `n8-arbitrary`，附加项目 `sun-ext,sun-main`，`-Jobs 6 -Clean`。
  没有在 Windows 或 Ubuntu 本地运行 Lean/Lake，没有停止共享会话。
- 唯一目标：`SevenEightComplete.lean`。
- 从该项目空构建缓存的真实输出：**{summary}**。
- 干净构建中最慢单模块：`{worst}`（{seconds} 秒）。这不是 15 秒以内的性能承诺。
- `{THEOREM}` 在干净构建中通过，依赖公理恰为
  `[propext, Classical.choice, Quot.sound]`。
- 本地源码传递闭包扫描 {len(paths)} 个模块（本项目 {local_n}、`sun-ext` {ext_n}、`sun-main` {main_n}），无 `sorry`、`admit`、`native_decide` 或 `axiom` 声明。
  同时，最终公理回执没有 `sorryAx` 或外部搜索假设。
- 23 个冻结主链文件与 Git 基线 `{OLD}` 的相应文件逐字节相同。
- 干净构建原始日志 SHA-256：`{rawsha}`。

## 原始验收行

```text
{final_pass.group(0)}
{checked_statement}
'{THEOREM}' depends on axioms: {axiom_line}
=== SUMMARY: {summary} ===
```

`-Clean` 覆盖 `n8-arbitrary` 目标的所有本项目依赖；上级项目由
`-ExtraProjects` 提供，Mathlib 使用该工具链的正常依赖缓存。

## 数值证书

| 槽数 | 混合模数 | 三角根轨道 | 预算 DAG 节点（含根） | DAG 边 |
|---:|---:|---:|---:|---:|
{statrows}

这里统计的是 `r78_sound_scalar.json` 的排序免除版；较早的
`SEVEN_EIGHT_COMPRESSION_PLAN.md` 用另一种节点/分支表示。

本次实测：{pk_text}
打包列（逆元、封顶权重）须先与原表逐项吻合；然后才用这些列检查每个
超阈值例外。未打包的静态分片独立检查比值袋、表覆盖和三角轨道。

## 已核验的定理签名

```lean
theorem SunDistinctPowers.distinct_powers_eight_arbitrary
    {{G : Type*}} [Group G]
    (h : ∀ g : G, ¬ (2 ≤ orderOf g ∧ orderOf g ≤ 9))
    (a : Fin 8 → G) (ha : Function.Injective a) :
    ∃ σ : Equiv.Perm (Fin 8),
      Function.Injective (fun i => a (σ i) ^ (i.val + 1))
```

原题的阶数排除条件仍保留；此前额外的
`MixedFiniteSevenEightCoverage` 已在同一闭包中实际证明，
不是最终定理的参数。所有数值证书都用纯内核验证，
不要求信任 C++/Python 生成过程。

`r78_sound_scalar_verify.py` 可独立审计原始数值数据；
`r78_assemble.py --wrappers-only` 重建派发和总装模块，
`r78_sound_render.py`、`r78_sound_chunks_render.py` 和
`r78_sound_pack_render.py` 可在独立输出目录生成检查分片。
复编使用提交的源码，不运行这些生成器。

## 复编

使用已同步源码的授权 Windows 项目，从已有的 Ubuntu 工作机短 SSH 启动：

```sh
python3 -B r78_cloud_async.py start r78_verify_replay SevenEightComplete.lean --clean
# 后台独立运行。约每 30–60 秒读取一次，而不是在 SSH 前台等待。
python3 -B r78_cloud_async.py poll r78_verify_replay
# 确认退出码为 0 后再收集并核验完整 stdout。
python3 -B r78_cloud_async.py collect r78_verify_replay /tmp/r78_verified.log
python3 -B r78_verify_complete.py /tmp/r78_verified.log
```

再次复编时使用新的 `r78_` 运行标识。
"""
    print(summary, actual, f'checked {len(paths)} local source files; 23 unchanged')
    if x.out:
        assert x.out.resolve()==(HERE/'COMPLETE_N8_VERIFICATION.md').resolve(),'unexpected report destination'
        x.out.write_text(md)

if __name__=='__main__':
    main()
