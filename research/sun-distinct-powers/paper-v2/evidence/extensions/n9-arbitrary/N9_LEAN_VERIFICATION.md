# 九槽 Lean 4 里程碑复编记录

本目录独立于 n8。下述是通过内核检查的阶段成果，不是任意群 n=9 的完整定理。仅使用调用时指定 Lean v4.33.1 的 Colab 验收；本地未运行 Lean 或 Lake。

## 里程碑 1：四矩代数、平移扣分与 34 个合数候选

脱钩任务 `n9_milestone_clean_a`：`-Project n9-arbitrary -ExtraProjects @('sun-ext','sun-main') -Jobs 6 -MemMB 8000 -Toolchain v4.33.1 -Clean`。目标为 `NinePathBudget.lean NineBonferroni.lean NineFiniteExact.lean NineFiniteHeavy.lean`，共 6 个本目录传递模块，全部重建通过。

```text
[PASS 1/6] NinePathBudget (6.1s)
[PASS 2/6] NineBonferroni (8.2s)
[PASS 3/6] NineFiniteData (13.8s)
[PASS 4/6] NineFiniteHeavy (7.3s)
[PASS 5/6] NineFiniteGuard (26.2s)
[PASS 6/6] NineFiniteExact (5.9s)
=== SUMMARY: 6/6 passed, 6 rebuilt, 0 failed, wall=46.0s ===
EXIT_CODE=0
```

原始日志 SHA-256：`7cbc756c48993021dee5282c13714b1335a00288f105226f37edb3c89b0245ba`。

- `NineBonferroni` 形式化逐整数截断不等式、颜色求和与失败分数的代数收尾。此里程碑还以三阶排列矩的归一化覆盖不等式为输入；不把它当成完整棋盘定理。
- `NinePathBudget` 直接在任意群的有限子集上证明平移交集的一步与幂次扣分；九槽长环的数值矛盾已经验证，图论边数与颜色分数的专用桥接仍另行验收。
- `NineFiniteData/Guard/Exact` 形式化：两个不同的正三重行权乘积同余时，满足 (81<d<729)、最小素因子 (>10) 的合数 (d) 恰落在 29 个混合合数或 5 个素数平方的候选表；对表内同时给出正同余与素因子见证。候选不是实际坏例，也不是完成匹配的证书。
- `NineFiniteHeavy` 形式化有限格线代数界和混合候选的短重标签算术盒守卫。完整外点上界与 34 个模数的递归覆盖仍未计作 Lean 验收。

本轮输出的定理公理均仅在 `[propext, Classical.choice, Quot.sound]` 中。以下为逐定理原始回执的公理部分：

```text
'SunDistinctPowers.NineLocal.three_set_overlap' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunDistinctPowers.NineLocal.iterative_overlap' depends on axioms: [propext, Quot.sound]
'SunDistinctPowers.NineLocal.translateOverlap_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunDistinctPowers.NineLocal.nine_four_or_longer_conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunDistinctPowers.NineLocal.repetition_le_fourBonferroni' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunDistinctPowers.NineLocal.bonferroni_score_of_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunDistinctPowers.NineLocal.nine_score_at_least_eighty' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunDistinctPowers.NineLocal.ten_score_at_least_ninety_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunDistinctPowers.NineLocal.nineLine_cost_bound' depends on axioms: [propext, Quot.sound]
'SunDistinctPowers.NineLocal.nineHeavyOK_of_candidate' depends on axioms: [propext]
'SunDistinctPowers.NineLocal.nineTripleProduct_mem' depends on axioms: [propext, Quot.sound]
'SunDistinctPowers.NineLocal.nineCandidateOfProducts' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunDistinctPowers.NineLocal.ninePowerCandidate_is_square' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunDistinctPowers.NineLocal.nineMixedCandidate_two_primes' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunDistinctPowers.NineLocal.nineMixedCandidate_hit' depends on axioms: [propext, Quot.sound]
'SunDistinctPowers.NineLocal.ninePowerCandidate_hit' depends on axioms: [propext, Quot.sound]
```

## 里程碑 2：四辐条、最短坏简单环和七组权重布局

`n9_fan_layout_clean`：同样的脱钩 Colab 参数和 `-Clean`，目标 `NineFanMinimal.lean NineLayoutsAssembly.lean NineFiniteHeavyBridge.lean`。

```text
[PASS 1/12] NineLayoutsAssign (2.8s)
[PASS 2/12] NineFanGain (6.7s)
[PASS 3/12] NineLayoutsData (7.3s)
[PASS 4/12] NineFan (6.9s)
[PASS 5/12] NineLayoutsAssembly (6.2s)
[PASS 6/12] NineFiniteData (14.1s)
[PASS 7/12] NineFanCount (5.5s)
[PASS 8/12] NineFiniteHeavy (7.3s)
[PASS 9/12] NineFiniteHeavyPowers (5.5s)
[PASS 10/12] NineFanEdges (12.8s)
[PASS 11/12] NineFiniteHeavyBridge (5.2s)
[PASS 12/12] NineFanMinimal (6.0s)
=== SUMMARY: 12/12 passed, 12 rebuilt, 0 failed, wall=37.9s ===
EXIT_CODE=0
```

原始日志 SHA-256：`023245d2600514fc990f71e4ce5905103a85a4cd3d748ac8dc1ba68a8bf4ff3e`。

- `NineFan/Gain/Count/Edges/Minimal`：在任意交换增益群的图上，选全局最短的非平衡闭步，证明它是简单环、无弦；四条辐条切出的四段补边闭步均较短并平衡，乘积消去辐条，矛盾。因此每个环外点至多三条辐条。缺边计数给出 (2E≤q(q-1)+6q+2\ell)，其中 (q=n-\ell)。
- `NineLayoutsData/Assign/Assembly`：七组非连续布局覆盖 20 种有序混合分拆，内部使用可验证的行槽双射；群内各块正确与跨块不相等由调用者提供。这不是各块数论已全过的回执。
- `NineFiniteHeavyBridge/Powers`：34 候选各自的短重标签算术护栏已核验，包括模 121 的已列例外。这不是完整 DAG 覆盖。

```text
'SunDistinctPowers.NineLayouts.assemble_on_assigned_slots' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunDistinctPowers.NineLayouts.valid_layout_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunDistinctPowers.NineLayouts.checked_ratios' does not depend on any axioms
'SunDistinctPowers.NineLayouts.checked_pairs' depends on axioms: [propext]
'SunDistinctPowers.NineFan.four_ordered_spokes_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunDistinctPowers.NineLayouts.assemble_mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunDistinctPowers.NineLayouts.slots_of_checked_layout' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunDistinctPowers.NineFan.shortest_bad_spoke_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunDistinctPowers.NineLocal.nineLine_cost_bound' depends on axioms: [propext, Quot.sound]
'SunDistinctPowers.NineLocal.nineHeavyOK_of_candidate' depends on axioms: [propext]
'SunDistinctPowers.NineLocal.nineHeavyPowerOK_of_candidate' depends on axioms: [propext]
'SunDistinctPowers.NineFan.complement_dart_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunDistinctPowers.NineFan.edge_budget_of_complement' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunDistinctPowers.NineFan.shortest_bad_cycle_edge_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunDistinctPowers.NineLocal.nineHeavy_no_wrap' depends on axioms: [propext, Quot.sound]
'SunDistinctPowers.NineLocal.nineHeavy_power_wrap' depends on axioms: [propext, Quot.sound]
'SunDistinctPowers.NineFan.closed_unit_gain_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunDistinctPowers.NineFan.exists_shortest_bad_simple_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 里程碑 3：真实棋盘四矩、单列插入、模 13 正端点

`n9_combinatorics_clean`：原脱钩 Colab 参数和 `-Clean`。目标
`NineBoardBonferroni.lean NineInsertionDegree.lean NinePrimeThirteen.lean NineModularWalk.lean`。

```text
[PASS 1/17] NineInsertion (6.7s)
[PASS 2/17] NinePrimeCheck (7.1s)
[PASS 3/17] NinePermutationExtension (8.0s)
[PASS 4/17] NineFanGain (8.4s)
[PASS 5/17] NineBonferroni (12.3s)
[PASS 6/17] NineInsertionDegree (6.2s)
[PASS 7/17] NinePrimeThirteenCore (7.4s)
[PASS 8/17] NineMoments (6.8s)
[PASS 9/17] NineFan (7.6s)
[PASS 10/17] NineFanCount (5.9s)
[PASS 11/17] NineBoardBonferroni (7.4s)
[PASS 12/17] NinePrimeThirteenData (9.6s)
[PASS 13/17] NinePrimeThirteen (5.5s)
[PASS 14/17] NineFanEdges (12.8s)
[PASS 15/17] NineFanMinimal (6.0s)
[PASS 16/17] NinePotential (5.8s)
[PASS 17/17] NineModularWalk (5.6s)
=== SUMMARY: 17/17 passed, 17 rebuilt, 0 failed, wall=52.0s ===
EXIT_CODE=0
```

原始日志 SHA-256：`283d2bc5df98f07fe94b21f8e8782cf7885945be2f27483b5eb896a2a57a9b63`。

- `NinePermutationExtension / NineMoments`：在 Lean 里显式补足任意部分双射，精确数出阶乘种扩充。交换两个有限和，得到任意阶的二项矩恒等式。
- `NineBoardBonferroni`：对每行、每列分别单射的有限棋盘，**真实**失败覆盖可推出截断四矩分数；无“已知矩恒等式”或“已知覆盖”的额外假设。九槽分数至少 80，十槽至少 98。
- `NineInsertion / NineInsertionDegree`：递增正权条件下的单列插入，以及给定已排序的闭邻域（可只漏一列）时的匹配。任意闭邻域的枚举桥另行验收。
- `NinePrimeThirteen`：模 13 的 220 个互异九列子集有固定正见证，已提升到任意顺序的九个互异单位；并非多重集定理。
- `NinePotential / NineModularWalk`：平衡有理势的匹配，以及沿闭路的模数乘积消去。仅依赖已过的短环图论底座，不把一般模数的九槽长环截断提前列为通过。

```text
'SunDistinctPowers.NineLocal.card_perm_extending' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunDistinctPowers.NineLocal.sum_choose_hitCount' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunDistinctPowers.NineLocal.bonferroni_board_score' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunDistinctPowers.NineLocal.nine_board_score_of_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunDistinctPowers.NineLocal.ten_board_score_of_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunDistinctPowers.EightLocal.NinePrimeData.strictCertificate' depends on axioms: [propext, Quot.sound]
'SunDistinctPowers.EightLocal.NinePrimeData.nineMatch13' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunDistinctPowers.NineFan.match_of_positive_balanced_gains' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunDistinctPowers.NineMod.walk_telescopes' depends on axioms: [propext, Quot.sound]
'SunDistinctPowers.NineMod.walk_gain_one_if_short' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[有限证书压缩与 Python 复播](n9_finite_compression.md) 单独记录了尚未计作 Lean 验收的 34 个合数、模 11 和模 13 投影数据。


## 里程碑 4：九槽循环类的通用截断、素数与四个平方

脱钩 Colab 批次 `n9_cyclic_clean_c` 使用 Lean 4.33.1、6 路、8000 MB 上限和 `-Clean`，目标为 `NineCyclicReduction.lean NineFiniteDirectedCap.lean NineTriangle529.lean NineFiniteProofHistogram.lean`。验收 54/54 全部重建、0 失败，Colab 179.0 秒；四次冷复编共覆盖 63 个不同的 n9 模块。

```text
[PASS 1/54] NineFanGain (8.7s)
[PASS 2/54] NineModularCast (9.6s)
[PASS 3/54] NineFiniteDirected (9.9s)
[PASS 4/54] NineLayoutsGoodEvents (12.1s)
[PASS 5/54] NineBonferroni (17.6s)
[PASS 6/54] NinePathBudget (12.2s)
[PASS 7/54] NinePermutationExtension (13.1s)
[PASS 8/54] NineFan (14.5s)
[PASS 9/54] NineLayoutsGoodDegree (12.2s)
[PASS 10/54] NinePrimeTransfer (3.3s)
[PASS 11/54] NineFiniteData (26.4s)
[PASS 12/54] NinePrimeCheck (10.7s)
[PASS 13/54] NineFanCount (9.1s)
[PASS 14/54] NineMoments (11.3s)
[PASS 15/54] NineFiniteProofDegreeLocal (10.6s)
[PASS 16/54] NineModularRows (11.8s)
[PASS 17/54] NineOverlapGraph (9.4s)
[PASS 18/54] NineFiniteProofBag (8.2s)
[PASS 19/54] NineBoardBonferroni (12.3s)
[PASS 20/54] NineFiniteDirectedCap (13.6s)
[PASS 21/54] NineFiniteProofHistogram (10.1s)
[PASS 22/54] NineFanEdges (21.6s)
[PASS 23/54] NineEventBridge (8.2s)
[PASS 24/54] NineModularScore (18.4s)
[PASS 25/54] NinePrimeThirteenCore (7.2s)
[PASS 26/54] NineFanMinimal (7.5s)
[PASS 27/54] NineFiniteGuard (40.1s)
[PASS 28/54] NinePotential (8.3s)
[PASS 29/54] NinePrimeThirteenData (11.9s)
[PASS 30/54] NineTriangle529 (9.0s)
[PASS 31/54] NineModularWalk (7.4s)
[PASS 32/54] NinePrimeThirteen (5.8s)
[PASS 33/54] NinePrimePermanentBase (27.5s)
[PASS 34/54] NineModularCutoff (6.4s)
[PASS 35/54] NinePrimePermanent1 (7.0s)
[PASS 36/54] NinePrimePermanent2 (13.3s)
[PASS 37/54] NinePrimePermanent3 (22.1s)
[PASS 38/54] NinePrimePermSix2 (9.6s)
[PASS 39/54] NinePrimePermSix5 (9.9s)
[PASS 40/54] NinePrimePermSix3 (10.4s)
[PASS 41/54] NinePrimePermSix1 (10.6s)
[PASS 42/54] NinePrimePermSix0 (10.6s)
[PASS 43/54] NinePrimePermSix4 (10.6s)
[PASS 44/54] NinePrimePermSix6 (5.5s)
[PASS 45/54] NinePrimePermanent4 (2.3s)
[PASS 46/54] NinePrimePermSeven1 (8.3s)
[PASS 47/54] NinePrimePermSeven0 (8.3s)
[PASS 48/54] NinePrimePermSeven2 (8.9s)
[PASS 49/54] NinePrimePermSeven3 (8.9s)
[PASS 50/54] NinePrimePermEight (10.4s)
[PASS 51/54] NinePrimePermanent5 (5.6s)
[PASS 52/54] NinePrimeFinite (5.8s)
[PASS 53/54] NinePowerCandidates (5.3s)
[PASS 54/54] NineCyclicReduction (5.3s)
=== SUMMARY: 54/54 passed, 54 rebuilt, 0 failed, wall=179.0s ===
EXIT_CODE=0
```

原始日志 SHA-256：`b1ffec8fd3ae565ef489b102a6285dd9029a5bf67ff740777110e14ce452e578`。

- `NineModularRows/EventBridge/ModularScore/ModularCutoff`：实际模碰撞接至九槽 Bonferroni 失败下界 80；最短坏环长至少 4 时由扇形缺边和三个路径扣分项得上界 78，矛盾。坏三角导致两个互不相等的三行权积同余，直接排除一切允许的 d ≥ 729。
- `NinePrimeFinite/PowerCandidates`：九行连续权的整数永久式及其与 728! 的 GCD 均已重建。素数 13 走已验的互异子集匹配；全部其它允许小素数、以及 121、289、361、529 的原模数互异单位列由缩放永久式判据处理。后四例无需假设其素数投影互异。
- `NineCyclicReduction`：无任何额外假设地处理所有允许的 d > 713；对全允许域，唯一尚未核完的循环类前提是列明的 29 个混合模数和 169。九列任意群总装还需完成异类布局与较短前缀的桥接。
- `NineFiniteDirectedCap / NineTriangle529 / NineFiniteProofHistogram`：通用矩形外列预算、529 坏三角唯一缩放根，以及通用直方图核验的可靠性均为已验增量。没有把耗尽内存的旧 529 直方图实例算作通过；529 用独立的永久式直接证明。

```text
'SunDistinctPowers.NineMod.failure_triple_products_with_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunDistinctPowers.NineMod.nine_unit_matching_at_or_above_729' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunDistinctPowers.NineMod.failure_has_composite_candidate' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunDistinctPowers.EightLocal.NinePrimeData.nineUnitMatchPrimeFinite' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunDistinctPowers.NineMod.nineUnitMatchPowerCandidateAway169' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunDistinctPowers.NineMod.nine_unit_matching_of_composite_coverage' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunDistinctPowers.NineMod.nine_unit_matching_above_713' depends on axioms: [propext, Classical.choice, Quot.sound]
```

独立的 [13 素数幂的 29 分拆路线](n9_prime13_lift_compression.md) 和短前缀菜单的 Python 回放也是本阶段产物，均没有计入上述 Lean 回执。完整九槽定理仍未验收。


## 里程碑 5：九槽任意群只余 30 个明确合数

脱钩 Colab 批次 `n9_full_group_clean_d` 使用 Lean 4.33.1、6 路、8000 MB 和 `-Clean`，目标 `NineFullReduction.lean NineInsertionDegreeBound.lean NineProjection11Pilot.lean`，新增引用已发布的 n8 项目缓存，仅清 n9 项目。81/81 全重建、0 失败，225.1 秒；五次冷复编共覆盖 91 个不同的 n9 模块。原始日志 SHA-256：`8c3c73cc65714b2d20c0d9db472c71cf07cd70fb023bae7db311256ca48be459`。

```text
[PASS 14/81] NineInsertionDegreeBound (8.7s)
[PASS 35/81] NinePrefixLayouts (10.2s)
[PASS 39/81] NinePrefixSpecial (10.8s)
[PASS 46/81] NinePrefixAssembly (8.5s)
[PASS 57/81] NineLayoutsGroup (18.8s)
[PASS 58/81] NineProjection11Pilot (6.4s)
[PASS 60/81] NineGroupAssembly (5.7s)
[PASS 79/81] NineCyclicReduction (5.3s)
[PASS 80/81] NineReduction (5.3s)
[PASS 81/81] NineFullReduction (5.5s)
=== SUMMARY: 81/81 passed, 81 rebuilt, 0 failed, wall=225.1s ===
EXIT_CODE=0
```

最后结论的签名（方括号内类型类照常由 Lean 自动提供）：

```lean
theorem SunDistinctPowers.distinct_powers_nine_of_finite_coverage
    {G : Type*} [Group G]
    (h : ∀ g : G, ¬ (2 ≤ orderOf g ∧ orderOf g ≤ 10))
    (finite : NineMod.RemainingCompositeNineCoverage) : DistinctPowersAt 9 G
```

```text
'SunDistinctPowers.distinct_powers_nine_of_finite_coverage' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunDistinctPowers.NineLayouts.nine_finite_mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunDistinctPowers.NinePrefix.prefix_group_matching' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunDistinctPowers.NineInsertion.degree_le_of_balanced_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunDistinctPowers.NinePrimeProjection11.prefix1234_checked' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- 七组非连续优良布局、大小模数的各块永久式/碰撞界，以及任意群异类有限阶分块、单例和无限阶尾部已接通。
- 0 至 7 的全部 128 个短前缀有序分拆已核验；原八槽菜单只需修补 6 的 4+2 与 7 的 5+2（各两种顺序）。新增块为 1,2,3,5 与 3,4,5,6,7。八槽直接引用之前冷复编的 `SevenEightComplete`，未修改 n8。因而最后结论已经**没有 EarlierWidths 前提**。
- 任意宽度的闭邻域单列插入应用正式推出所有三角平衡时失败图最大度不超过 k−3。
- 模 11 的十槽零和补列、删列传递，以及 47 行小前缀的逐项正见证已验收；这份 81 模块回执**尚不证明全部模 11 多重集**。辐射到 11 个混合模数需要另验全量分片。
- 当前唯一未封闭的前提 `RemainingCompositeNineCoverage` 正好是 29 个混合模数与平方 169 的九单位匹配。没有把纸笔/Python 数据算作 Lean 回执。

独立 Python 可复播模 13 的一种较省归一化：把最多重数的余数缩放到 1，只需 20,846 个多重集。它是后续证书方案，不属于本里程碑的 Lean 验收。


## 里程碑 6：模 11 全多重集覆盖，循环尾部从 30 缩为 19

脱钩 Colab 批次 `n9_eleven_full_clean_e` 使用 Lean 4.33.1、6 路、8000 MB 和 `-Clean`，目标 `NinePostElevenReduction.lean`。148/148 全部重建、0 失败，288.1 秒；六次冷复编共覆盖 188 个不同的 n9 模块。原始日志 SHA-256：`578cf65056bc3f1039d2025ade03f92ad73ed75a9ece07ba44b0c90f7853a4c5`。

```text
[PASS 33/148] NineProjection11Tiling (5.7s)
[PASS 38/148] NineProjection11Tile000 (11.2s)
[PASS 146/148] NineProjection11Tile093 (8.7s)
[PASS 147/148] NineProjection11All (20.0s)
[PASS 148/148] NinePostElevenReduction (5.6s)
=== SUMMARY: 148/148 passed, 148 rebuilt, 0 failed, wall=288.1s ===
EXIT_CODE=0
'SunDistinctPowers.NinePrimeProjection11.nineUnitMatching_of_dvd11' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunDistinctPowers.NineMod.nine_unit_matching_of_post11_coverage' depends on axioms: [propext, Classical.choice, Quot.sound]
```

把九列补成零和十列，核验全部 9,252 种排序多重集的正见证。Lean 结构递归枚举覆盖域，逐行只检查给出的排列与互异输出，不运行匹配搜索。94 张数据分片均实际重建。删去补列时利用完整十单位权可整体平移，使补列恰用去第十权；所得九槽结论允许其模 11 投影重复，并提升到每个含因子 11 的原模数。

从旧循环尾部去掉 143、187、209、253、319、341、407、451、473、517、649；剩余 19 个明确模数：

```text
169, 221, 247, 299, 323, 377, 391, 403, 437, 481, 527,
533, 551, 559, 589, 629, 689, 697, 713
```

[锐格点外栏预算独立复播](n9_finite_sharp_residual.md) 仅为模 13 投影之后的九混合模数实验，不属于本次 Lean 回执。


## 续跑检查点：暂不能读回 Windows 原批次（2026-12-18 UTC）

- 已完成且发布的最后一批 Lean 冷验仍是上方里程碑 6：148/148 全重建，循环尾部为 19 个指定模数。
- 模 13 的 102 张分片已逐源同步。脱钩冷验 `n9_both_projections_clean_f` 的目标是 `NineGroupPostProjections.lean`；20:59:15 UTC 最后成功读回 **246/282**、尚无失败，显示到 `NineProjection13Tile070`。没有拿到退出码或最终公理回执，因而**不能将模 13 投影或任意群九槽最终定理记作通过**。
- 21:28:27 UTC 再查，HP-SE9 仍未响应；严格 IPv4、IPv6 连接均曾超时。没有中止原任务、重启共享 Colab 会话、重提交或在两台本机运行 Lean/Lake。
- 联通后先读已经存在的四条后台日志：`n9_both_projections_clean_f`、`n9_triangle_629_1`、`n9_sharp_629_1`、`n9_629_node5`；只有实际结束或报错才决定下一条命令。原 `NineComplete.lean` 的 407 个本项目静态依赖源及最后九模数已留在 `n9-formalization-staging`（`a7eeb69`），静态数目不是冷验通过数。
- [固定行首撞的纸笔界和独立复播](n9_anchor_overlap_bound.md) 已单独发布（`05d8191`）：九/十槽失败分数分别至少 87/106；新九槽阈值配锐外栏只有 71 根、零子边。此项是数学与 Python 回查而非 Lean；可选 `NineCompleteAnchor87.lean` 草稿只留在同一 staging 分支。原路线源码和已过验的 n8 都没有改动。
