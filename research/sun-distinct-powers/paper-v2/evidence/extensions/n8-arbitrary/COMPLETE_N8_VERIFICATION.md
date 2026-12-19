# 任意群 n = 8：完整 Lean 验收回执

- 时间：2026-12-18 18:53 UTC
- 环境：Windows 原 Colab 包装器，`lean-cpu`，Lean `v4.33.1`；
  `n8-arbitrary`，附加项目 `sun-ext,sun-main`，`-Jobs 6 -Clean`。
  没有在 Windows 或 Ubuntu 本地运行 Lean/Lake，没有停止共享会话。
- 唯一目标：`SevenEightComplete.lean`。
- 从该项目空构建缓存的真实输出：**628/628 passed, 628 rebuilt, 0 failed, wall=1518.8s**。
- 干净构建中最慢单模块：`Six221Part450_8`（312.1 秒）。这不是 15 秒以内的性能承诺。
- `SunDistinctPowers.distinct_powers_eight_arbitrary` 在干净构建中通过，依赖公理恰为
  `[propext, Classical.choice, Quot.sound]`。
- 本地源码传递闭包扫描 655 个模块（本项目 628、`sun-ext` 4、`sun-main` 23），无 `sorry`、`admit`、`native_decide` 或 `axiom` 声明。
  同时，最终公理回执没有 `sorryAx` 或外部搜索假设。
- 23 个冻结主链文件与 Git 基线 `8c7a001` 的相应文件逐字节相同。
- 干净构建原始日志 SHA-256：`af9037325b7f1e4a2c4968b3bf95bc58eba2b0e85f6f20ea1bc0da417b4c7157`。

## 原始验收行

```text
[PASS 628/628] SevenEightComplete (5.3s)
SunDistinctPowers.distinct_powers_eight_arbitrary.{u_1} {G : Type u_1} [Group G]
  (h : ∀ (g : G), ¬(2 ≤ orderOf g ∧ orderOf g ≤ 9)) (a : Fin 8 → G) (ha : Function.Injective a) :
  ∃ σ, Function.Injective fun i => a (σ i) ^ (↑i + 1)
'SunDistinctPowers.distinct_powers_eight_arbitrary' depends on axioms: [propext, Classical.choice, Quot.sound]
=== SUMMARY: 628/628 passed, 628 rebuilt, 0 failed, wall=1518.8s ===
```

`-Clean` 覆盖 `n8-arbitrary` 目标的所有本项目依赖；上级项目由
`-ExtraProjects` 提供，Mathlib 使用该工具链的正常依赖缓存。

## 数值证书

| 槽数 | 混合模数 | 三角根轨道 | 预算 DAG 节点（含根） | DAG 边 |
|---:|---:|---:|---:|---:|
| 7 | 9 | 69 | 69 | 0 |
| 8 | 15 | 199 | 324 | 146 |

这里统计的是 `r78_sound_scalar.json` 的排序免除版；较早的
`SEVEN_EIGHT_COMPRESSION_PLAN.md` 用另一种节点/分支表示。

本次实测：137 个打包数值模块；最慢 `r78_sound_packcert_8_437_data`（28.5 秒）。
打包列（逆元、封顶权重）须先与原表逐项吻合；然后才用这些列检查每个
超阈值例外。未打包的静态分片独立检查比值袋、表覆盖和三角轨道。

## 已核验的定理签名

```lean
theorem SunDistinctPowers.distinct_powers_eight_arbitrary
    {G : Type*} [Group G]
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
