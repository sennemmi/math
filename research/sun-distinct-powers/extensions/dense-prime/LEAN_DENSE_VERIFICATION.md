# Lean 4.33.1 · 第七轮已归档模块洁净验收

**62/62 通过，全部洁净重建，0 失败；174 条实际公理回执。** 实际 Colab 重建壁钟 43.1 s，不含等待共享锁、源同步和 Windows 轮询。使用授权的 Windows 脱钩包装器，工作会话仍为 lean-cpu；原生锁与其他项目共享。两台本机都未运行 Lean/Lake，未停止共享会话。

本冷验的提交快照为 `141fb89`（恰含下表 62 个模块）。其后短批获验模块的单独回执见增量记录；未将它们计入本次冷验。

运行回显 clean=1，有 DONE EXIT_CODE=0；Git 中本目录的每个已跟踪 Lean 源码在触发前、编译完成后均逐一核对 Windows SHA-256。校验同时确认 UTF-8 无 BOM、无禁止的证明逃逸语法。未通过的本地个人草稿不在提交或此次目标列表内。

参数：`-Session lean-cpu -Project dense-prime -ExtraProjects @("sun-main") -Jobs 6 -Clean`。以下为完整目标与实际重建耗时：

| 模块 | SHA-256 | 重建 |
|---|---|---:|
| [DenseOneHole](lean/DenseOneHole.lean) | `d0abcec74492b918cd10661bead0264a7435761fab0c194a3b6f526dca0c6a04` | 1.7 s |
| [DensePrimeAbelianBalance](lean/DensePrimeAbelianBalance.lean) | `d7dc6b77338cabf6d215a9d1d6a343c3115abb3089c5f66dd553963ba2de8021` | 8.9 s |
| [DensePrimeAbelianCharacters](lean/DensePrimeAbelianCharacters.lean) | `bcee2fb84a08b2c77471565517c9faec1443a9fb2a52866e6929ab7417dba170` | 9.6 s |
| [DensePrimeAdjacentOpposite](lean/DensePrimeAdjacentOpposite.lean) | `13c871de8b0974510db74b36fb9d48337e737fde998de55799dbf852ab7ed8e7` | 1.4 s |
| [DensePrimeAntipodalDistanceTwo](lean/DensePrimeAntipodalDistanceTwo.lean) | `fb56e89e34d01a6228f0649e22e3a2ccc23b265e8c3776c505021ef052254555` | 7.3 s |
| [DensePrimeAntipodalOddDistance](lean/DensePrimeAntipodalOddDistance.lean) | `280d42c19006d1edfe5601cf055e1466cecc2b511534e806f4643fc425ef0569` | 3.7 s |
| [DensePrimeBinaryCarry](lean/DensePrimeBinaryCarry.lean) | `146f2ab0d7220697182f677670b5c0a4192544e3490319db4e3c7aa3ec67dbc7` | 1.2 s |
| [DensePrimeBonferroniInsertion](lean/DensePrimeBonferroniInsertion.lean) | `84c113741b7d7bea2b4cc1f1116acfd1960ebf7703b846a21db23308140e9fd9` | 13.2 s |
| [DensePrimeBothAntipodal](lean/DensePrimeBothAntipodal.lean) | `4b71a9a42a5dd963d85c0869c52a5cfbfe067daecbb24572b368bb3b3fb40121` | 3.8 s |
| [DensePrimeC6TwoHole](lean/DensePrimeC6TwoHole.lean) | `add22c17712f125f8c12492a2f29a86c496f67d84db60ee43764eca6aed6e22f` | 3.6 s |
| [DensePrimeCliqueLLL](lean/DensePrimeCliqueLLL.lean) | `26660558f7d90175e971479b1eb0ac628b60bdcfeb66b1c64797c7f74a3d2ef1` | 3.4 s |
| [DensePrimeCliquePermutations](lean/DensePrimeCliquePermutations.lean) | `d31e4a7f635219d51a5a2269127503a2cdbe9f70d15a35c1a98e111144ab2d2c` | 4.0 s |
| [DensePrimeCliquePoly](lean/DensePrimeCliquePoly.lean) | `164db86b5864550ada77dde5749ffceb3d041d50dc348304f0b74a6ff51e1a63` | 2.2 s |
| [DensePrimeCommonPairMain](lean/DensePrimeCommonPairMain.lean) | `76e33cb56f79bf549c77f7c694b287b317b7fa4af3499be23904ac79b9503216` | 3.4 s |
| [DensePrimeCutBackbone](lean/DensePrimeCutBackbone.lean) | `32e68fc25cbce7d04da979986e540764bdc759f9228c86be45303e0c4fa59312` | 2.1 s |
| [DensePrimeF2SmallHoles](lean/DensePrimeF2SmallHoles.lean) | `76c599be6ad7cdc45b7a9dfb6996b1eb9aa93b23018bb7d18e22a57ab72da7e5` | 3.2 s |
| [DensePrimeF2ThreeHole](lean/DensePrimeF2ThreeHole.lean) | `032945dabd02b5882299a2c23e9c47e93a101f6a8fa1698d0fb49c681adbab2d` | 4.2 s |
| [DensePrimeF2ThreeHoleFrame](lean/DensePrimeF2ThreeHoleFrame.lean) | `75a3bd1e290be1e3cccc31a87797a80b8c1a8d904b628ccbf1d82463477d82b6` | 3.7 s |
| [DensePrimeF2ThreeHoleTemplates](lean/DensePrimeF2ThreeHoleTemplates.lean) | `0a286efa2d52bc380adeec722fb2ce5b1b872f44a08dfddc29d267eb5d7d6800` | 4.2 s |
| [DensePrimeF2TwoHole](lean/DensePrimeF2TwoHole.lean) | `81f4cece8b2670aa8ceb01f95cb459f5363796d669999bed19345f1c6bdd0505` | 3.9 s |
| [DensePrimeF2TwoHoleExact](lean/DensePrimeF2TwoHoleExact.lean) | `b4db93fd97be34774839e9284e6f91e67b5a2dc116dee74d040cd11858568c64` | 3.2 s |
| [DensePrimeFinMissingOne](lean/DensePrimeFinMissingOne.lean) | `31398bf6967707e0cd8a560d0c2b4f8fb13c28dbea512ca9108f8d3670eca21c` | 2.3 s |
| [DensePrimeFourierFiber](lean/DensePrimeFourierFiber.lean) | `23622af18782ac1c431693d9647c9523cf5c73861bace0755d3726d34c04a884` | 1.5 s |
| [DensePrimeIncidenceParity](lean/DensePrimeIncidenceParity.lean) | `4c2fd6628d909c82ba7ab7eafdd37e081e113af7aa439abb0c5c6d9fe227c9b5` | 2.9 s |
| [DensePrimeLiftInterface](lean/DensePrimeLiftInterface.lean) | `206ccc1408dd9a1146161757eb8f9ff147a47188b5f1b6e43d6feb2f25d653b1` | 0.9 s |
| [DensePrimeLiftRealization](lean/DensePrimeLiftRealization.lean) | `d04830efc633560e13be5f5233dcf853b318bd81bb86ebefcdda308e4bb8e6d0` | 3.0 s |
| [DensePrimeMajorArcRank](lean/DensePrimeMajorArcRank.lean) | `f0c4df200a77d35924b3a47763c0f54b2b5abef60e685698f6f3b6a521ce835c` | 4.4 s |
| [DensePrimeMixedParityLift](lean/DensePrimeMixedParityLift.lean) | `5009ce617cd12985a8b7c80f35617ab1af04f45fb068c25067f3354df5193590` | 3.5 s |
| [DensePrimeMixedParityPath](lean/DensePrimeMixedParityPath.lean) | `9d3e3508994967e88d5fecb988a093b3762cad7867e5f6c223a0fb2f32942ac9` | 3.5 s |
| [DensePrimeOddAntipodalUnits](lean/DensePrimeOddAntipodalUnits.lean) | `afcb9775ed0a1dbcd170d87ff63ae66945d70696e0e30e4a3e67c94121f269d7` | 2.0 s |
| [DensePrimeOddPathColours](lean/DensePrimeOddPathColours.lean) | `051d7caf9fcc64f608674ab343e9a8d1c1a80bef25a1acfc0411150fd08095f2` | 2.5 s |
| [DensePrimeOddPathConnectivity](lean/DensePrimeOddPathConnectivity.lean) | `e2c934f6891afe3c2f46bd4614a875ae24b23c83843d0e334440098663811d8e` | 2.9 s |
| [DensePrimeOddPathResources](lean/DensePrimeOddPathResources.lean) | `c41a70b7f943a1bf6b2d7cf9025f0d496970c0303d22c1d36e9a3c1c88252b51` | 3.1 s |
| [DensePrimeOddPathWiring](lean/DensePrimeOddPathWiring.lean) | `8d114ec6779163ad0ae60388411ae2f6687ccd7bea6cd07d2ef0e7fa7f75f361` | 2.6 s |
| [DensePrimeOddPrimeTransfer](lean/DensePrimeOddPrimeTransfer.lean) | `6ccc29923567dd8774b491ced74d7d10c7144120421546a07968ab90dd9a53c1` | 3.2 s |
| [DensePrimeOddUnitLift](lean/DensePrimeOddUnitLift.lean) | `1f2622d3cd80584e7504bcd941ce293deb7630e4d3fb4323c243ee62555d4f53` | 2.5 s |
| [DensePrimeOddUnitPath](lean/DensePrimeOddUnitPath.lean) | `4edcbb1fd0c2c701e0a410c2e548e078df29879bed7402ab7d56a69f5aed0cba` | 3.7 s |
| [DensePrimePartitionIE](lean/DensePrimePartitionIE.lean) | `07a47cfd0dd5ebe79f10dc39d063cb375c261c6adbce73bb8f354cb3edfa6921` | 2.6 s |
| [DensePrimePartitionMatrix](lean/DensePrimePartitionMatrix.lean) | `d6a68da06ddf5265282966aa7f6f84a22fca505df9f0129c0125e168b45a25a7` | 2.9 s |
| [DensePrimePathBitBalance](lean/DensePrimePathBitBalance.lean) | `e5c5dcc3e43428574bad99e92b52070ce099ed2534338746a81db5dfda695756` | 3.4 s |
| [DensePrimePathPhases](lean/DensePrimePathPhases.lean) | `927777e37eadb319d616b0cbfdb65fd9cb63f1f4fe74429516f60e125f398784` | 2.7 s |
| [DensePrimePathSlots](lean/DensePrimePathSlots.lean) | `b65b1cf0168fcf238eaa645f6bc29623a85f12bca44235a5f24a72becc3d457a` | 1.7 s |
| [DensePrimePathTerminal](lean/DensePrimePathTerminal.lean) | `9455f6310f0edfce52e6422f0c9702296ff9f03e8e88e1b991df4960c0d6e843` | 2.4 s |
| [DensePrimePermutationMoments](lean/DensePrimePermutationMoments.lean) | `c83f1b56c472be34c90350d553fbccd55c6def7e39db98e0793bdd7680d1f735` | 2.3 s |
| [DensePrimePrimitiveLine](lean/DensePrimePrimitiveLine.lean) | `28e1a928c56c06896ab8daf253fa82086d3ef1dbfd85da84812bbc5d0edb680b` | 2.6 s |
| [DensePrimeProjectionNormalization](lean/DensePrimeProjectionNormalization.lean) | `28da0ac845c2ffd588f5a6c9507b2de04af08f4be1f17e17773eba058b5cff38` | 2.5 s |
| [DensePrimeQuadraticEnvelope](lean/DensePrimeQuadraticEnvelope.lean) | `39fa9a18e13a61be26a69a153f696b18f1a0e693f05a1f578ac422bac1adb0ff` | 3.0 s |
| [DensePrimeResidualExponent](lean/DensePrimeResidualExponent.lean) | `b32ff831f9884ddf00aaab790d3967b66af0f54a89aeef0692e88d6aaf777bc2` | 4.3 s |
| [DensePrimeSignedCycle](lean/DensePrimeSignedCycle.lean) | `2601d7f708c600f09bbdd8e58ed344c4563c5c8ad107b24512458429656ff4ae` | 4.6 s |
| [DensePrimeSignedLift](lean/DensePrimeSignedLift.lean) | `259dc6efa247968ab277658890f9571580f2ea7217736779cfc9fef6740bd917` | 3.1 s |
| [DensePrimeSparseParseval](lean/DensePrimeSparseParseval.lean) | `fc2a7e341e7ffaa12cb2c28503e10c27cdbbc2d8476fa94571bf4c55e19830f3` | 8.1 s |
| [DensePrimeTUAbelianFiber](lean/DensePrimeTUAbelianFiber.lean) | `b0727ab14879f02d84485622007087f6da458666ad816d552e862ad71fc989d6` | 3.3 s |
| [DensePrimeTreeParity](lean/DensePrimeTreeParity.lean) | `7b2d2a293d2f85d6b7d176cb4924fc4c8644ffb70297c4ff6b8954e767817d78` | 0.5 s |
| [DensePrimeTriangleClosedIncidence](lean/DensePrimeTriangleClosedIncidence.lean) | `c2af5b2b8000c2089f6246c8c565d33cc81fffa7101c94e77fb0030442dc2c69` | 3.2 s |
| [DensePrimeTriangleIncidence](lean/DensePrimeTriangleIncidence.lean) | `56fd6d0988800953e87a19e64d9f92b19ca10f0445e830470590169de465fca7` | 2.6 s |
| [DensePrimeTripleExponent](lean/DensePrimeTripleExponent.lean) | `f739b65e29009ea5eb3ac67f65042bd08328ac2acfaa504ccb248544deae1f96` | 3.3 s |
| [DensePrimeTwoCutSums](lean/DensePrimeTwoCutSums.lean) | `536bd3224ab936bb49178078ba2ca928a73dd62d77bde0dda8af1a6fc4548285` | 2.0 s |
| [DensePrimeTwoHolePrimeBranches](lean/DensePrimeTwoHolePrimeBranches.lean) | `30f45270b10ce9b4d8dea534c811f227c35c806fe1d59ca01e3067de13ba081f` | 3.5 s |
| [DensePrimeTwoHolePrimeTransfer](lean/DensePrimeTwoHolePrimeTransfer.lean) | `0cedf92d7e4854f3a5e119213d0b1f5e540b8fff4e88dafd1d38cea85ee32e5e` | 3.2 s |
| [DensePrimeTwoHoleSmallTrees](lean/DensePrimeTwoHoleSmallTrees.lean) | `cdaea040a79f6a406599f287710afc0bc8a5cca41fbe96b6871e18729f94a153` | 16.4 s |
| [DensePrimeTwoHoleTransport](lean/DensePrimeTwoHoleTransport.lean) | `dfb2b280fffb1963b2ad10c126ad70638d1cc49b9b8303aa87f91f7ad00c0667` | 2.8 s |
| [DensePrimeTwoPartitionTU](lean/DensePrimeTwoPartitionTU.lean) | `9e0a44ecda0c17ab941540f844e12196db8e60f25d90856e6f297ec791c5c274` | 2.8 s |

## 公理的实际输出

**P** = `propext`，**C** = `Classical.choice`，**Q** = `Quot.sound`。没有其他公理。

**DenseOneHole**
- `DensePrime.oneHole_rainbow`：P, C, Q

**DensePrimeAbelianBalance**
- `DensePrime.AbelianBalance.doubling_fiber_half`：P, C, Q
- `DensePrime.AbelianBalance.pair_extension`：P, C, Q
- `DensePrime.AbelianBalance.distinct_pair_sum_iff`：P, C, Q
- `DensePrime.AbelianBalance.triple_extension`：P, C, Q
- `DensePrime.AbelianBalance.pair_finset_balance`：P, C, Q
- `DensePrime.AbelianBalance.triple_finset_balance`：P, C, Q

**DensePrimeAbelianCharacters**
- `DensePrime.AbelianCharacters.character_sum_zero`：P, C, Q
- `DensePrime.AbelianCharacters.Pairing.dual_delta`：P, C, Q
- `DensePrime.AbelianCharacters.Pairing.vector_delta`：P, C, Q
- `DensePrime.AbelianCharacters.Pairing.shift_normalized`：P, C, Q
- `DensePrime.AbelianCharacters.Pairing.balanced_shift`：P, C, Q

**DensePrimeAdjacentOpposite**
- `DensePrime.AdjacentOpposite.opposite_adjacent_rainbow`：P, C, Q

**DensePrimeAntipodalDistanceTwo**
- `DensePrime.AntipodalDistanceTwo.antipodal_gap_two`：P, C, Q
- `DensePrime.AntipodalDistanceTwo.antipodal_gap_two_scaled`：P, C, Q

**DensePrimeAntipodalOddDistance**
- `DensePrime.AntipodalOddDistance.antipodal_odd_distance`：P, C, Q

**DensePrimeBinaryCarry**
- `DensePrime.BinaryCarry.encode_inj`：P, Q
- `DensePrime.BinaryCarry.encode_surj`：P, Q
- `DensePrime.BinaryCarry.encode_add_mod`：P, Q

**DensePrimeBonferroniInsertion**
- `DensePrime.BonferroniInsertion.truncate_indicator`：P, C, Q
- `DensePrime.BonferroniInsertion.scaled_colour_bound`：P, C, Q
- `DensePrime.BonferroniInsertion.bonferroni_lower`：P, C, Q
- `DensePrime.BonferroniInsertion.position_bijective`：P, Q
- `DensePrime.BonferroniInsertion.unique_forbidden`：P, C, Q
- `DensePrime.BonferroniInsertion.single_column_insertion`：P, C, Q

**DensePrimeBothAntipodal**
- `DensePrime.BothAntipodal.both_antipodal_rainbow`：P, C, Q

**DensePrimeC6TwoHole**
- `DensePrime.C6TwoHole.normalized`：P, C, Q
- `DensePrime.C6TwoHole.prime_seven_unconditional`：P, C, Q
- `DensePrime.C6TwoHole.all_two_holes`：P, C, Q
- `DensePrime.C6TwoHole.prime_seven`：P, C, Q

**DensePrimeCliqueLLL**
- `DensePrime.CliqueLLL.clique_delete_eq`：P, C, Q
- `DensePrime.CliqueLLL.four_clique_positive`：P, C, Q
- `DensePrime.CliqueLLL.avoidance_ratio_mono`：P, C, Q
- `DensePrime.CliqueLLL.avoidance_positive`：P, C, Q

**DensePrimeCliquePermutations**
- `DensePrime.CliquePermutations.holds_force`：P, C, Q
- `DensePrime.CliquePermutations.force_preserves`：P, C, Q
- `DensePrime.CliquePermutations.undo_recover`：P, C, Q
- `DensePrime.CliquePermutations.permutation_lopsided`：P, C, Q
- `DensePrime.CliqueBoard.row_clique`：P, C, Q
- `DensePrime.CliqueBoard.col_clique`：P, C, Q
- `DensePrime.CliqueBoard.rainbow_of_line_loads`：P, C, Q

**DensePrimeCliquePoly**
- `DensePrime.CliquePoly.poly_deletion`：P, C, Q
- `DensePrime.CliquePoly.avoiding_count_step`：P, C, Q
- `DensePrime.CliquePoly.four_clique_exists`：P, C, Q

**DensePrimeCommonPairMain**
- `DensePrime.CommonPairMain.alternating_lower`：P, C, Q
- `DensePrime.CommonPairMain.coeff_sum_bound`：P, C, Q
- `DensePrime.CommonPairMain.normalized_common_pair_main`：P, C, Q

**DensePrimeCutBackbone**
- `DensePrime.CutBackbone.segments`：P, Q
- `DensePrime.CutBackbone.all_of_crossing`：P, Q
- `DensePrime.CutBackbone.all_of_two_witnesses`：P, Q

**DensePrimeF2SmallHoles**
- `DensePrime.F2SmallHoles.both_bijective`：P, C, Q
- `DensePrime.F2SmallHoles.oneHole`：P, C, Q

**DensePrimeF2ThreeHole**
- `DensePrime.F2ThreeHole.normalized_threeHole`：P, C, Q
- `DensePrime.F2ThreeHole.threeHole`：P, C, Q
- `DensePrime.F2ThreeHole.threeHoleAllDimensions`：P, C, Q

**DensePrimeF2ThreeHoleFrame**
- `DensePrime.F2ThreeHole.normalizePair`：P, C, Q
- `DensePrime.F2ThreeHole.normalizeThree`：P, C, Q
- `DensePrime.F2ThreeHole.normalizeFour`：P, C, Q

**DensePrimeF2ThreeHoleTemplates**
- `DensePrime.F2ThreeHole.standard_overlap`：P, C, Q
- `DensePrime.F2ThreeHole.standard_disjoint`：P, C, Q
- `DensePrime.F2ThreeHole.standard_same_two`：P, C, Q
- `DensePrime.F2ThreeHole.standard_same_three`：P, C, Q
- `DensePrime.F2ThreeHole.standard_same_large`：P, C, Q

**DensePrimeF2TwoHole**
- `DensePrime.F2TwoHole.difference_template`：P, C, Q
- `DensePrime.F2TwoHole.twoHole`：P, C, Q

**DensePrimeF2TwoHoleExact**
- `DensePrime.F2TwoHoleExact.sum_all_vectors`：P, C, Q
- `DensePrime.F2TwoHoleExact.twoHole_iff`：P, C, Q

**DensePrimeFinMissingOne**
- `DensePrime.FinMissingOne.surj_off`：P, C, Q

**DensePrimeFourierFiber**
- `DensePrime.FourierFiber.lift_congr_iff`：P, C, Q
- `DensePrime.FourierFiber.unitFiberEquiv`：P, Q

**DensePrimeIncidenceParity**
- `DensePrime.IncidenceParity.reach_boundary`：P, C, Q
- `DensePrime.IncidenceParity.solve_off_root`：P, C, Q
- `DensePrime.IncidenceParity.solve_iff_sum_zero`：P, C, Q

**DensePrimeLiftInterface**
- `DensePrime.LiftInterface.lift_rainbow`：P, Q

**DensePrimeLiftRealization**
- `DensePrime.LiftRealization.profile_properties`：P, Q
- `DensePrime.LiftRealization.lift_with_triangle_equations`：P, C, Q

**DensePrimeMajorArcRank**
- `DensePrime.MajorArcRank.cycle_rank_ge`：P, C, Q
- `DensePrime.MajorArcRank.round5_exponent`：P, C, Q
- `DensePrime.MajorArcRank.round6_exponent`：P, C, Q

**DensePrimeMixedParityLift**
- `DensePrime.MixedParityLift.mixed_parity_rainbow`：P, C, Q

**DensePrimeMixedParityPath**
- `DensePrime.MixedParityPath.path_bijective`：P, C, Q
- `DensePrime.MixedParityPath.endpoints`：P, Q
- `DensePrime.MixedParityPath.edge_colour`：P, Q
- `DensePrime.MixedParityPath.a_colour_crosses_every_cut`：P, Q

**DensePrimeOddAntipodalUnits**
- `DensePrime.OddAntipodalUnits.odd_antipodal_unit_gap`：P, C, Q

**DensePrimeOddPathColours**
- `DensePrime.OddPathColours.projected_colour`：P, Q
- `DensePrime.OddPathColours.colour_bits_of_projected_collision`：P, C, Q

**DensePrimeOddPathConnectivity**
- `DensePrime.OddPathConnectivity.connected_to_free`：P, C, Q

**DensePrimeOddPathResources**
- `DensePrime.OddPathResources.side_profiles`：P, C, Q
- `DensePrime.OddPathResources.row_profiles`：P, C, Q
- `DensePrime.OddPathResources.col_profiles`：P, C, Q

**DensePrimeOddPathWiring**
- `DensePrime.OddPathWiring.resource_colour`：P, Q
- `DensePrime.OddPathWiring.resource_free`：P, Q
- `DensePrime.OddPathWiring.walk_reverse`：无
- `DensePrime.OddPathWiring.incident`：P, Q
- `DensePrime.OddPathWiring.hop`：P, Q
- `DensePrime.OddPathWiring.tag_ne_missing`：P, C, Q

**DensePrimeOddPrimeTransfer**
- `DensePrime.OddPrimeTransfer.prime_odd_unit_two_hole`：P, C, Q
- `DensePrime.OddPrimeTransfer.safe_prime_distinct_two_hole`：P, C, Q

**DensePrimeOddUnitLift**
- `DensePrime.OddUnitLift.rainbow_at_odd_unit_path`：P, C, Q
- `DensePrime.OddUnitLift.odd_unit_two_hole`：P, C, Q

**DensePrimeOddUnitPath**
- `DensePrime.OddUnitPath.vertices_bijective`：P, Q
- `DensePrime.OddUnitPath.projected_colours`：P, Q
- `DensePrime.OddUnitPath.endpoints_and_deleted_colour`：P, Q
- `DensePrime.OddUnitPath.matching_indices_cross`：P, Q

**DensePrimePartitionIE**
- `DensePrime.PartitionIE.sum_signedTerm`：P, C, Q
- `DensePrime.PartitionIE.weighted_partition_ie`：P, C, Q

**DensePrimePartitionMatrix**
- `DensePrime.PartitionMatrix.incidence_minor_small`：P, C, Q
- `DensePrime.PartitionMatrix.incidence_fiber_le`：P, C, Q

**DensePrimePathBitBalance**
- `DensePrime.PathBitBalance.two_segment_color_bits`：P, C, Q
- `DensePrime.PathBitBalance.traverse_eq`：P, C, Q

**DensePrimePathPhases**
- `DensePrime.PathPhases.phases_for_segments`：P, C, Q
- `DensePrime.PathSlots.encoded_injective`：P, Q
- `DensePrime.PathSlots.encoded_range`：P, C, Q

**DensePrimePathSlots**
- `DensePrime.PathSlots.holds_mask`：P, Q
- `DensePrime.PathSlots.slots_onto`：P, Q
- `DensePrime.PathSlots.slots_injective`：P
- `DensePrime.PathSlots.rainbow_of_index`：C, Q

**DensePrimePathTerminal**
- `DensePrime.PathSlots.slots_onto_boundary`：P, Q
- `DensePrime.PathSlots.encoded_range_boundary`：P, C, Q

**DensePrimePermutationMoments**
- `DensePrime.PermutationMoments.card_agree`：P, C, Q

**DensePrimePrimitiveLine**
- `DensePrime.PrimitiveLine.slopes_eq`：P
- `DensePrime.PrimitiveLine.direction_parameter`：P
- `DensePrime.PrimitiveLine.card_line`：P, C, Q

**DensePrimeProjectionNormalization**
- `DensePrime.ProjectionNormalization.project_encode`：P, Q
- `DensePrime.ProjectionNormalization.encode_project`：P, Q
- `DensePrime.ProjectionNormalization.swap_cols`：Q
- `DensePrime.ProjectionNormalization.swap_rows`：Q
- `DensePrime.ProjectionNormalization.flip_projected_column`：P, C, Q
- `DensePrime.ProjectionNormalization.normalize_actual`：P, C, Q

**DensePrimeQuadraticEnvelope**
- `DensePrime.QuadraticEnvelope.triangle_bound`：P, C, Q
- `DensePrime.QuadraticEnvelope.modular_affine_collinear`：P, C, Q

**DensePrimeResidualExponent**
- `DensePrime.ResidualExponent.closed_slot_exponent`：P, C, Q
- `DensePrime.ResidualExponent.new_threshold_parameters`：P, C, Q

**DensePrimeSignedCycle**
- `DensePrime.SignedCycle.integral_cycle_balance`：P, C, Q
- `DensePrime.SignedCycle.matching_of_signed_potentials`：P, C, Q

**DensePrimeSignedLift**
- `DensePrime.SignedLift.collision_shift`：P, Q
- `DensePrime.SignedLift.label_bound`：P, C, Q
- `DensePrime.SignedLift.normalized_label_mod`：P, Q
- `DensePrime.SignedLift.multiplier_mod_prime_ne_zero`：P, C, Q

**DensePrimeSparseParseval**
- `DensePrime.SparseParseval.sparse_second_moment`：P, C, Q
- `DensePrime.SparseParseval.normalized_sparse_second_moment`：P, C, Q

**DensePrimeTUAbelianFiber**
- `DensePrime.TUAbelianFiber.act_injective_of_unit_det`：P, C, Q
- `DensePrime.TUAbelianFiber.fiber_card_le`：P, C, Q

**DensePrimeTreeParity**
- `DensePrime.TreeParity.total_solves`：P
- `DensePrime.TreeParity.root_constraint_iff`：P

**DensePrimeTriangleClosedIncidence**
- `DensePrime.TriangleClosedIncidence.solve_closed`：P, C, Q
- `DensePrime.TriangleClosedIncidence.sum_carries`：P, C, Q
- `DensePrime.TriangleClosedIncidence.checksum_from_packed_sums`：P, Q

**DensePrimeTriangleIncidence**
- `DensePrime.TriangleIncidence.boundary_triangle`：P, C, Q
- `DensePrime.TriangleIncidence.boundary_resource`：P, C, Q
- `DensePrime.TriangleIncidence.solve_open`：P, C, Q

**DensePrimeTripleExponent**
- `DensePrime.TripleExponent.triple_slot_exponent`：P, C, Q
- `DensePrime.TripleExponent.explicit_triple_parameters`：P, C, Q

**DensePrimeTwoCutSums**
- `DensePrime.TwoCutSums.left_colour_gap`：P, C, Q
- `DensePrime.TwoCutSums.right_colour_gap`：P, C, Q
- `DensePrime.TwoCutSums.colour_without_local_partner`：P, C, Q

**DensePrimeTwoHolePrimeBranches**
- `DensePrime.TwoHolePrimeBranches.interval_holes`：P, C, Q
- `DensePrime.TwoHolePrimeBranches.endpoint_ratio_pow4_ne_one`：P, C, Q
- `DensePrime.TwoHolePrimeBranches.prime_antipodal_odd_distance`：P, C, Q

**DensePrimeTwoHolePrimeTransfer**
- `DensePrime.TwoHolePrimeTransfer.prime_unit_exponents`：P, C, Q
- `DensePrime.TwoHolePrimeTransfer.prime_mixed_parity`：P, C, Q

**DensePrimeTwoHoleSmallTrees**
- `DensePrime.TwoHoleSmallTrees.tree20_checked`：无
- `DensePrime.TwoHoleSmallTrees.tree36_checked`：无
- `DensePrime.TwoHoleSmallTrees.witness20_valid`：无
- `DensePrime.TwoHoleSmallTrees.witness36_valid`：无

**DensePrimeTwoHoleTransport**
- `DensePrime.TwoHoleTransport.transport`：C, Q
- `DensePrime.TwoHoleTransport.transpose`：C, Q
- `DensePrime.TwoHoleTransport.translate`：P, C, Q
- `DensePrime.TwoHoleTransport.residue_matching`：P, C, Q
- `DensePrime.TwoHoleTransport.mixed_residue`：P, C, Q
- `DensePrime.TwoHoleTransport.multiplicative_coordinates`：P, C, Q

**DensePrimeTwoPartitionTU**
- `DensePrime.TwoPartitionTU.det_small`：P, C, Q
- `DensePrime.TwoPartitionTU.minor_det_small`：P, C, Q

## 严格范围

- **追加实际奇底层分支：** 投影步长为单位且两洞投影非退化时，真实高位布线和匹配已经过核。
- **追加实际素数乘法分支：** 奇单位步的全高位匹配已传输到素数非零乘法；当底层为素数时，含非零、非等距和非相反投影差的一般分支。
- **全约束位校验：** 所有顶点都受约束时，连通关联图的求解充要条件及实际进位总和核已验；尚不是剩余偶底层分支的自动证明。
- **追加对径距二：** 每个满足本模块精确参数的循环阶，对径行洞和相距二的列洞有实际匹配；已核其单元倍乘转移。
- **追加奇侧对径：** 另一侧投影洞距是单位时，奇底层完整缩放转接已经过验。
- **追加小素数：** C₆ 九种规范两洞的正证书与全板传输已核，覆盖 p=7。

- **完整 Lean 结论：** 本目录的一洞 Möbius，以及初等阿贝尔 2 群的一洞、精确两洞和全维三洞。三洞顶层为 `DensePrime.F2ThreeHole.threeHoleAllDimensions`。

- **素数两洞：** 已验版本含双侧对径、相邻列洞、偶底层实际异奇偶及一侧对径/另一侧奇投影的分支。不存在已验 `DensePrime.twoHole_all_primes` 总定理；未宣称奇底层通用 CRT、偶底层全部同奇偶和高整除分支均已核。

- **大模数：** 已有实际棋盘四团局部引理、平方行列式与有符号碰撞归一化、真正单列插入等单元。完整几何负荷以及有符号循环势全拼接还未把两条纸笔模数界变成无条件的 Lean 总定理。

- **Theorem F：** 两分拆全幺模、有限群纤维、秩与指数、交错主和、对偶条件下的正交和稀疏二次恒等式、缺色平衡补点等均通过。分离特征族存在性、种子集中、完整稀疏估计与三频段拼接仍不是已验的 Theorem F。

- **纸笔阈值：** [统一纸笔主证明](UNIFIED_DENSE_PRIME_PROOF.md)给出原问题 K=N₁=2^358、薄层接缝 `47900√q(ln q)^(3/2)`；[配对型残余稳定性](ROUND7_STABLE_PAIR_FRONTIER.md)另给 `n≥2^6000000` 时的 `δ=6/59+1/500000`。两组参数不得混用。这些整体阈值不是由上面的 Lean 模块得出的。

- **洁净快照范围：** 本页的 62/62 和 174 条输出对应正文所列的历史提交快照；随后已有其他模块分别真实重编过验，详见 [增量记录](ROUND7_LEAN_PROGRESS.md)。归档源文件数已达 69，但目前没有覆盖全部 69 个目标的全量冷验回执。不能把本页当作两洞总定理、完整平方包络、有符号大模数总定理或完整 Fourier 证明的 Lean 验收。

具体第七轮各阶段和范围另开 [增量验收记录](ROUND7_LEAN_PROGRESS.md)。

<details><summary>第六轮历史洁净验收</summary>

# Lean 4.33.1 · 第六轮 Colab 洁净验收

**通过 20/20；洁净重建 20，失败 0。** 复验第五轮的 6 个模块，新验 14 个。Ubuntu 仅作 SSH 同步与 Python 检查；到 Windows 后用原包装器提交到 50 GB Colab 的共享会话，不在 Ubuntu 或 Windows 本机运行 Lean/Lake。同一会话经原生共用锁、`-Session lean-cpu -Project dense-prime -ExtraProjects @("sun-main") -Jobs 6 -Clean`，实测 Colab 重建壁钟 17.6 s（不含传输和排队）。运行回显实际为 `clean=1`。

会话原始预热回执设置了 `leanprover/lean4:v4.33.1`，Mathlib revision 为 `0df444a360eaa60ab8c11dca51a86af692955474`。本次运行前在 Windows 逐一核对 20 份源码的 SHA-256；以下哈希同时等于本次提交文件的字节哈希。所有文件均为 UTF-8 无 BOM，未使用放行证明空缺的命令或原生判定；未改动冻结主链，也未停止会话。

## 文件和重建时间

| 模块 | 首次验收轮次 | SHA-256 | 重建时间 |
|---|---:|---|---:|
| [DenseOneHole](lean/DenseOneHole.lean) | 5 | `d0abcec74492b918cd10661bead0264a7435761fab0c194a3b6f526dca0c6a04` | 1.7 s |
| [DensePrimeAdjacentOpposite](lean/DensePrimeAdjacentOpposite.lean) | 6 | `13c871de8b0974510db74b36fb9d48337e737fde998de55799dbf852ab7ed8e7` | 1.6 s |
| [DensePrimeBinaryCarry](lean/DensePrimeBinaryCarry.lean) | 5 | `146f2ab0d7220697182f677670b5c0a4192544e3490319db4e3c7aa3ec67dbc7` | 1.0 s |
| [DensePrimeBothAntipodal](lean/DensePrimeBothAntipodal.lean) | 5 | `4b71a9a42a5dd963d85c0869c52a5cfbfe067daecbb24572b368bb3b3fb40121` | 3.5 s |
| [DensePrimeF2SmallHoles](lean/DensePrimeF2SmallHoles.lean) | 6 | `76c599be6ad7cdc45b7a9dfb6996b1eb9aa93b23018bb7d18e22a57ab72da7e5` | 2.8 s |
| [DensePrimeF2TwoHole](lean/DensePrimeF2TwoHole.lean) | 6 | `81f4cece8b2670aa8ceb01f95cb459f5363796d669999bed19345f1c6bdd0505` | 3.7 s |
| [DensePrimeF2TwoHoleExact](lean/DensePrimeF2TwoHoleExact.lean) | 6 | `b4db93fd97be34774839e9284e6f91e67b5a2dc116dee74d040cd11858568c64` | 2.2 s |
| [DensePrimeFourierFiber](lean/DensePrimeFourierFiber.lean) | 5 | `23622af18782ac1c431693d9647c9523cf5c73861bace0755d3726d34c04a884` | 1.1 s |
| [DensePrimeIncidenceParity](lean/DensePrimeIncidenceParity.lean) | 6 | `4c2fd6628d909c82ba7ab7eafdd37e081e113af7aa439abb0c5c6d9fe227c9b5` | 2.5 s |
| [DensePrimeLiftInterface](lean/DensePrimeLiftInterface.lean) | 5 | `206ccc1408dd9a1146161757eb8f9ff147a47188b5f1b6e43d6feb2f25d653b1` | 0.8 s |
| [DensePrimeLiftRealization](lean/DensePrimeLiftRealization.lean) | 6 | `d04830efc633560e13be5f5233dcf853b318bd81bb86ebefcdda308e4bb8e6d0` | 3.0 s |
| [DensePrimeMajorArcRank](lean/DensePrimeMajorArcRank.lean) | 6 | `f0c4df200a77d35924b3a47763c0f54b2b5abef60e685698f6f3b6a521ce835c` | 4.3 s |
| [DensePrimeMixedParityPath](lean/DensePrimeMixedParityPath.lean) | 6 | `9d3e3508994967e88d5fecb988a093b3762cad7867e5f6c223a0fb2f32942ac9` | 3.4 s |
| [DensePrimePartitionIE](lean/DensePrimePartitionIE.lean) | 6 | `07a47cfd0dd5ebe79f10dc39d063cb375c261c6adbce73bb8f354cb3edfa6921` | 2.3 s |
| [DensePrimePartitionMatrix](lean/DensePrimePartitionMatrix.lean) | 6 | `d6a68da06ddf5265282966aa7f6f84a22fca505df9f0129c0125e168b45a25a7` | 1.6 s |
| [DensePrimePathBitBalance](lean/DensePrimePathBitBalance.lean) | 6 | `e5c5dcc3e43428574bad99e92b52070ce099ed2534338746a81db5dfda695756` | 2.7 s |
| [DensePrimeTUAbelianFiber](lean/DensePrimeTUAbelianFiber.lean) | 6 | `b0727ab14879f02d84485622007087f6da458666ad816d552e862ad71fc989d6` | 2.1 s |
| [DensePrimeTreeParity](lean/DensePrimeTreeParity.lean) | 5 | `7b2d2a293d2f85d6b7d176cb4924fc4c8644ffb70297c4ff6b8954e767817d78` | 0.7 s |
| [DensePrimeTwoHoleSmallTrees](lean/DensePrimeTwoHoleSmallTrees.lean) | 6 | `cdaea040a79f6a406599f287710afc0bc8a5cca41fbe96b6871e18729f94a153` | 12.7 s |
| [DensePrimeTwoPartitionTU](lean/DensePrimeTwoPartitionTU.lean) | 6 | `9e0a44ecda0c17ab941540f844e12196db8e60f25d90856e6f297ec791c5c274` | 2.3 s |

## 主定理和公理

以下为洁净重编的实际 `#print axioms` 回执。**P** = `propext`，**C** = `Classical.choice`，**Q** = `Quot.sound`；无其他公理。

- **DenseOneHole**：任意域的一洞 Möbius 彩虹匹配。
  - `DensePrime.oneHole_rainbow`：P, C, Q
- **DensePrimeAdjacentOpposite**：受限两洞整定理：循环表规范化行洞 0,h，列洞 0,1。
  - `DensePrime.AdjacentOpposite.opposite_adjacent_rainbow`：P, C, Q
- **DensePrimeBinaryCarry**：两层二元表示和加法进位。
  - `DensePrime.BinaryCarry.encode_inj`：P, Q
  - `DensePrime.BinaryCarry.encode_surj`：P, Q
  - `DensePrime.BinaryCarry.encode_add_mod`：P, Q
- **DensePrimeBothAntipodal**：双侧均删对径对的循环两洞整定理。
  - `DensePrime.BothAntipodal.both_antipodal_rainbow`：P, C, Q
- **DensePrimeF2SmallHoles**：伴随算子及维数至少 2 的一洞匹配。
  - `DensePrime.F2SmallHoles.both_bijective`：P, C, Q
  - `DensePrime.F2SmallHoles.oneHole`：P, C, Q
- **DensePrimeF2TwoHole**：通过两次坐标消元证明两洞充分性。
  - `DensePrime.F2TwoHole.difference_template`：P, C, Q
  - `DensePrime.F2TwoHole.twoHole`：P, C, Q
- **DensePrimeF2TwoHoleExact**：总向量和为零；不同洞差是两洞匹配的精确充要条件。
  - `DensePrime.F2TwoHoleExact.sum_all_vectors`：P, C, Q
  - `DensePrime.F2TwoHoleExact.twoHole_iff`：P, C, Q
- **DensePrimeFourierFiber**：循环模提升和单位枢轴纤维接口。
  - `DensePrime.FourierFiber.lift_congr_iff`：P, C, Q
  - `DensePrime.FourierFiber.unitFiberEquiv`：P, Q
- **DensePrimeIncidenceParity**：路径仅贡献端点；连通图边奇偶方程的充要条件。
  - `DensePrime.IncidenceParity.reach_boundary`：P, C, Q
  - `DensePrime.IncidenceParity.solve_off_root`：P, C, Q
  - `DensePrime.IncidenceParity.solve_iff_sum_zero`：P, C, Q
- **DensePrimeLiftInterface**：槽位覆盖和分离推出带进位完美彩虹提升。
  - `DensePrime.LiftInterface.lift_rainbow`：P, Q
- **DensePrimeLiftRealization**：零/单/双槽与局部三角奇偶推出提升接口。
  - `DensePrime.LiftRealization.profile_properties`：P, Q
  - `DensePrime.LiftRealization.lift_with_triangle_equations`：P, C, Q
- **DensePrimeMajorArcRank**：圈秩下界；第五、六轮残余指数不等式。
  - `DensePrime.MajorArcRank.cycle_rank_ge`：P, C, Q
  - `DensePrime.MajorArcRank.round5_exponent`：P, C, Q
  - `DensePrime.MajorArcRank.round6_exponent`：P, C, Q
- **DensePrimeMixedParityPath**：偶底层异奇偶 Hamilton 路径的双射、色序与跨切口重色。
  - `DensePrime.MixedParityPath.path_bijective`：P, C, Q
  - `DensePrime.MixedParityPath.endpoints`：P, Q
  - `DensePrime.MixedParityPath.edge_colour`：P, Q
  - `DensePrime.MixedParityPath.a_colour_crosses_every_cut`：P, Q
- **DensePrimePartitionIE**：置换稳定子符号消去及带权容斥的排列式。
  - `DensePrime.PartitionIE.sum_signedTerm`：P, C, Q
  - `DensePrime.PartitionIE.weighted_partition_ie`：P, C, Q
- **DensePrimePartitionMatrix**：具体两分拆矩阵的单位非零子式与枢轴纤维界。
  - `DensePrime.PartitionMatrix.incidence_minor_small`：P, C, Q
  - `DensePrime.PartitionMatrix.incidence_fiber_le`：P, C, Q
- **DensePrimePathBitBalance**：跨切口重色对和单色满足两段高位奇偶。
  - `DensePrime.PathBitBalance.two_segment_color_bits`：P, C, Q
  - `DensePrime.PathBitBalance.traverse_eq`：P, C, Q
- **DensePrimeTUAbelianFiber**：单位行列式经伴随矩阵作用在任意有限阿贝尔群上；自由变量控制纤维。
  - `DensePrime.TUAbelianFiber.act_injective_of_unit_det`：P, C, Q
  - `DensePrime.TUAbelianFiber.fiber_card_le`：P, C, Q
- **DensePrimeTreeParity**：布尔树的子树和与根约束。
  - `DensePrime.TreeParity.total_solves`：P
  - `DensePrime.TreeParity.root_constraint_iff`：P
- **DensePrimeTwoHoleSmallTrees**：两张小树与八个实际两洞匹配的内核有限证书。
  - `DensePrime.TwoHoleSmallTrees.tree20_checked`：无
  - `DensePrime.TwoHoleSmallTrees.tree36_checked`：无
  - `DensePrime.TwoHoleSmallTrees.witness20_valid`：无
  - `DensePrime.TwoHoleSmallTrees.witness36_valid`：无
- **DensePrimeTwoPartitionTU**：每列至多一正一负的整数矩阵全幺模性。
  - `DensePrime.TwoPartitionTU.det_small`：P, C, Q
  - `DensePrime.TwoPartitionTU.minor_det_small`：P, C, Q

## 纸笔与 Lean 的边界

- **素数两洞。** [第四轮报告](ROUND4_ENDPOINT_TWO_HOLE.md) 的全素数两洞定理仍是完整纸笔证明。此次 Lean 新增对径—相邻的完整两洞规范型、混合奇偶路径的重数/高位子定理、通用关联图和槽位提升、以及两个指定小树与八张实际匹配。**未有全素数 `twoHole_all_primes` 的形式化总装。** 混合奇偶的端到端接线、奇底层和其余偶底层分支不计作已验。另有[独立的直接高位纸笔证明](ROUND6_MIXED_PARITY_LIFT.md)；对应 Python 脚本实际检查 73,600 张完整匹配。
- **初等 2 群。** 维数至少 2 的单洞和任意两洞精确充要定理已验收。第三洞的分案和很小维数的剩余边界只见[纸笔报告](ABELIAN_FRONTIER_ROUND6.md)，未声称已验。
- **阿贝尔 Fourier。** 两分拆全幺模、指定非零枢轴后的精确纤维上界、单圈秩与主弧实数不等式已验。带权容斥已验的是按排列求和的式子；把它重组为 (10) 的循环块阶乘权重、完整部分配对秩合计、稀疏递推和 Parseval，以及整个 Fourier 正性或阈值定理都没有形式化。
- **全局参数。** [统一报告](UNIFIED_DENSE_PRIME_PROOF.md) 的稠密阈值 \(K=2^{20000}\) 与全局阈值 \(N_1=2^{66450}\)，以及 [前沿报告](ABELIAN_FRONTIER_ROUND6.md) 的洞数指数和条件性线性窗，均是纸笔结果。两个 Python 回放验证精确参数和有限样本，既不是 Lean 定理，也不是纸笔证明的假设。

</details>


## 2026-12-19 · D1219：有符号分量分离（独立增量）

- `lean/DensePrimeSignedGainSeparation.lean`，源码 SHA-256：`1367fa0ca7438ee9e3c68b677868a3c23bed6370a1d0ff6117b8d411ddcb10a3`。
- 结论 `DensePrime.SignedGainSeparation.separate_components`：有限集上的非零实势若在各分量内单射，可以分别乘正比例常数，获得全局单射且不改变各分量内的有符号比值。
- `lean-cpu`（Lean 4.33.1），目标 `DensePrimeSignedGainSeparation.lean` 的 `-Clean` 回执：**1/1，1 rebuilt，0 failed，1.9 s，DONE EXIT_CODE=0**。Windows 原始日志 `d1219_sepclean01.log` SHA-256：`45c5e290b4c58a77a5b9e283a0049639d7fd0a73d56c03fe62bf425134a75296`。
- `#print axioms`：`[propext, Classical.choice, Quot.sound]`。仅此模块洁净通过；不据此声称大模数提升、二次包络或全素数两洞总定理已完成。


## D1219 · Colab 洁净增量（2026-12-19 07:59:00，Windows 本地时钟）

Lean 4.33.1，`DensePrimeFewCollisions`, `DensePrimeCyclicOneHole` 所在批次：**14/14 passed, 14 rebuilt, 0 failed, wall=12.2s；DONE EXIT_CODE=0**。源日志 `d1219_coupleclean01.log` SHA-256：`680c63e06bb6c413ec36707e7935d6842497b80e6f1ac844b34eec5208e55bc6`。

- `DensePrimeFewCollisions.lean`（3.3s），源码 SHA-256：`349285a74a2ae21f8d9df98f2a91fa6b203ad61604777a31d7f42935855ff7ca`。
  - `DensePrime.FewCollisions.card_strict`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.FewCollisions.rainbow`：`[propext, Classical.choice, Quot.sound]`。
- `DensePrimeCyclicOneHole.lean`（2.2s），源码 SHA-256：`84d573add381031f3b2bb7f13307f5ec6dc0fab1b43aea5849b6de0323ff407e`。
  - `DensePrime.CyclicOneHole.exact_missing_colour`：`[propext, Quot.sound]`。
  - `DensePrime.CyclicOneHole.canonical_rainbow`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.CyclicOneHole.one_hole_even_cyclic`：`[propext, Classical.choice, Quot.sound]`。

只覆盖上述模块及日志中重建的依赖；不把未在本批次通过的端到端定理列为成果。


## D1219 · Colab 洁净增量（2026-12-19 08:01:30，Windows 本地时钟）

Lean 4.33.1，`DensePrimeGainPaths`, `DensePrimeEvenModFourParameters`, `DensePrimePrimitiveLine` 所在批次：**3/3 passed, 3 rebuilt, 0 failed, wall=4.0s；DONE EXIT_CODE=0**。源日志 `d1219_basiclean02.log` SHA-256：`bb334d1c0d4504db540970ad4b7095b3646639ac223502b4163c4ed1d8a67765`。

- `DensePrimeGainPaths.lean`（1.9s），源码 SHA-256：`e83a788de81c3c404daad80e1edfcc5fd198df306f50eea0eb0dea63e8c4e1f8`。
  - `DensePrime.GainPaths.gain_path_independent`：`[propext]`。
  - `DensePrime.GainPaths.exists_potential`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.GainPaths.exists_signed_rational_potential`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.GainPaths.separates_after_reduction`：`[propext, Classical.choice, Quot.sound]`。
- `DensePrimeEvenModFourParameters.lean`（4.0s），源码 SHA-256：`e8c38dbc844b51992cd74f3993d584f979b6d7b90b8caf85f9e3b1832009e130`。
  - `DensePrime.EvenModFourParameters.base_bounds`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.EvenModFourParameters.large_bounds`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.EvenModFourParameters.ladder_or_exception`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.EvenModFourParameters.exceptional_lt`：`[]`。
- `DensePrimePrimitiveLine.lean`（2.0s），源码 SHA-256：`28e1a928c56c06896ab8daf253fa82086d3ef1dbfd85da84812bbc5d0edb680b`。
  - `DensePrime.PrimitiveLine.slopes_eq`：`[propext]`。
  - `DensePrime.PrimitiveLine.direction_parameter`：`[propext]`。
  - `DensePrime.PrimitiveLine.card_line`：`[propext, Classical.choice, Quot.sound]`。

只覆盖上述模块及日志中重建的依赖；不把未在本批次通过的端到端定理列为成果。


## D1219 · Colab 洁净增量（2026-12-19 08:11:39，Windows 本地时钟）

Lean 4.33.1，`DensePrimeGainCycles`, `DensePrimeSignedGainArithmetic`, `DensePrimeSignedNormalizedAll`, `DensePrimeSignedLargeModulus` 所在批次：**13/13 passed, 13 rebuilt, 0 failed, wall=14.5s；DONE EXIT_CODE=0**。源日志 `d1219_signedfull01.log` SHA-256：`242716a5a08c8af00cf59d6474a142401a77061d2062d67c4f5cf28a418a2caa`。

- `DensePrimeGainCycles.lean`（1.7s），源码 SHA-256：`9df1cbac8ed29b23628297b07684094067557d078eaae9acefe131506ae6b18a`。
  - `DensePrime.GainCycles.erase_loops`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.GainCycles.all_closed_gain_one`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.GainCycles.exists_potential_of_short_checks`：`[propext, Classical.choice, Quot.sound]`。
- `DensePrimeSignedGainArithmetic.lean`（2.6s），源码 SHA-256：`77baea6975e819752a2753c9c1d9cb79ac3b8d68a30f03fd193a70e4f828e89b`。
  - `DensePrime.SignedGainArithmetic.walk_congruence`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.SignedGainArithmetic.short_closed_integer`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.SignedGainArithmetic.witness_ratio`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.SignedGainArithmetic.short_closed_gain`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.SignedGainArithmetic.exists_signed_potentials`：`[propext, Classical.choice, Quot.sound]`。
- `DensePrimeSignedNormalizedAll.lean`（3.3s），源码 SHA-256：`dd4ca094f579b76b2b962af24d0d80d0138d1f070a872170d88dc9ae0b1bfe69`。
  - `_private.DensePrimeSignedNormalizedAll.0.DensePrime.SignedNormalizedAll.connected_inj`：`[propext,  Classical.choice,  Quot.sound]`。
  - `DensePrime.SignedNormalizedAll.normalized_rainbow`：`[propext, Classical.choice, Quot.sound]`。
- `DensePrimeSignedLargeModulus.lean`（3.2s），源码 SHA-256：`92c7eec772749ad472cb8156ce0ef2b70ced87ed2632a039df175c21d1e4fcbc`。
  - `DensePrime.SignedLargeModulus.from_two_collisions`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.SignedLargeModulus.rainbow`：`[propext, Classical.choice, Quot.sound]`。

只覆盖上述模块及日志中重建的依赖；不把未在本批次通过的端到端定理列为成果。


## D1219 · Colab 洁净增量（2026-12-19 08:14:05，Windows 本地时钟）

Lean 4.33.1，`DensePrimeIntervalUnits`, `DensePrimeSignedInterval` 所在批次：**15/15 passed, 15 rebuilt, 0 failed, wall=16.5s；DONE EXIT_CODE=0**。源日志 `d1219_signedintervalclean01.log` SHA-256：`520165f3d9f465c2b73e02322c6c1c32659bb9f989d83728636ea453bd991afd`。

- `DensePrimeIntervalUnits.lean`（2.3s），源码 SHA-256：`bfa98a9d9058ea9b50af20de8fd943f427516cd9963d6e13194ff88909959a50`。
  - `DensePrime.IntervalUnits.width_lt_minFac`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.IntervalUnits.offset_width_lt_minFac`：`[propext, Classical.choice, Quot.sound]`。
- `DensePrimeSignedInterval.lean`（2.6s），源码 SHA-256：`52af0dc0fc5e776bc3f33387f4b9471c53acad40e419e3183498dd28b86be68a`。
  - `DensePrime.SignedInterval.rainbow`：`[propext, Classical.choice, Quot.sound]`。

只覆盖上述模块及日志中重建的依赖；不把未在本批次通过的端到端定理列为成果。


## D1219 · Colab 洁净增量（2026-12-19 08:18:10，Windows 本地时钟）

Lean 4.33.1，`DensePrimeDirectionCutoff`, `DensePrimeSquareSlope`, `DensePrimeDirectionMass`, `DensePrimeQuadraticAggregate`, `DensePrimeNormalBoardLoads`, `DensePrimeNormalBoardCounts`, `DensePrimeNormalBoardRowCounts`, `DensePrimeQuadraticColumnCount`, `DensePrimeQuadraticTrace`, `DensePrimeQuadraticBoardBound`, `DensePrimeQuadraticAll`, `DensePrimeQuadraticInterval` 所在批次：**18/18 passed, 18 rebuilt, 0 failed, wall=21.5s；DONE EXIT_CODE=0**。源日志 `d1219_quadintervalclean01.log` SHA-256：`e5e7ba6ce9f62df97350499708110bd166df22a6ce130628d35d19a97d100a6b`。

- `DensePrimeDirectionCutoff.lean`（2.7s），源码 SHA-256：`dfcfaa221c3e47e320c33743e07af63ae761d5c2619cc0b0fa8d4bc83210e6f1`。
  - `DensePrime.DirectionCutoff.upperMass_lt`：`[propext]`。
  - `DensePrime.DirectionCutoff.tick_upper`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.DirectionCutoff.truncation`：`[propext, Classical.choice, Quot.sound]`。
- `DensePrimeSquareSlope.lean`（2.1s），源码 SHA-256：`578a56c15460b97947a168360f0a5be78302f5bc8b0f19ce87c451631f6a3593`。
  - `DensePrime.SquareSlope.trace_direction`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.SquareSlope.same_direction_same_slope`：`[propext, Quot.sound]`。
- `DensePrimeDirectionMass.lean`（4.4s），源码 SHA-256：`fefc836564ecd4e3bb4f4f7dff34a60b71e7b953be29561e23bac6e38d24c4be`。
  - `DensePrime.DirectionMass.total_ticks`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.DirectionMass.short_mass_le`：`[propext, Classical.choice, Quot.sound]`。
- `DensePrimeQuadraticAggregate.lean`（2.0s），源码 SHA-256：`904fb66eac9b9fbdf6dbeb63f91fa46977da27577365f586412e3e76160b237c`。
  - `DensePrime.QuadraticAggregate.cutoff_mass`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.QuadraticAggregate.trace_aggregate`：`[propext, Classical.choice, Quot.sound]`。
- `DensePrimeNormalBoardLoads.lean`（2.2s），源码 SHA-256：`298fa6133f9ddb1507b50942d613d3ac8fdba771d523ca214a9ba1e5b6d428f7`。
  - `DensePrime.NormalBoardLoads.sum_column_load`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.NormalBoardLoads.row_energy_bound`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.NormalBoardLoads.row_load_of_exact_counts`：`[propext, Classical.choice, Quot.sound]`。
- `DensePrimeNormalBoardCounts.lean`（1.8s），源码 SHA-256：`cae981a21a68c8c67d6ec10ab278a618c8ebc4a291eb141821c990563252c7ec`。
  - `DensePrime.NormalBoardCounts.colour_energy`：`[propext, Classical.choice, Quot.sound]`。
- `DensePrimeNormalBoardRowCounts.lean`（1.9s），源码 SHA-256：`6c819edc054e6d0bb0941c63630e1ef5794adf2fac51048a1eeddfb63b445bae`。
  - `DensePrime.NormalBoardRowCounts.row_count`：`[propext, Classical.choice, Quot.sound]`。
- `DensePrimeQuadraticColumnCount.lean`（2.1s），源码 SHA-256：`852d97b4a8e7cfbbabe507a42a1dd22f8640e9d6305381370bb1d5c36fd9bc58`。
  - `DensePrime.QuadraticColumnCount.column_count`：`[propext, Classical.choice, Quot.sound]`。
- `DensePrimeQuadraticTrace.lean`（2.1s），源码 SHA-256：`63264bf2627b316a9e468553ac0bde8d243cf72480a715b82d080e9fd08a1f3c`。
  - `DensePrime.QuadraticTrace.normal`：`[propext, Quot.sound]`。
  - `DensePrime.QuadraticTrace.ratio_injective`：`[propext, Quot.sound]`。
  - `DensePrime.QuadraticTrace.long_trace`：`[propext, Classical.choice, Quot.sound]`。
- `DensePrimeQuadraticBoardBound.lean`（4.1s），源码 SHA-256：`6e37edbfd4e3cb64cd41e746b23e2ca26f4cd0e44657626ffa0c107f62104e0c`。
  - `DensePrime.QuadraticBoardBound.rainbow_of_quadratic_column_bound`：`[propext,  Classical.choice,  Quot.sound]`。
- `DensePrimeQuadraticAll.lean`（2.6s），源码 SHA-256：`afc85e2b10681761b8577ad62d02966d42b0a26098d1db39f5d6ec14c4e7aa95`。
  - `DensePrime.QuadraticAll.rainbow`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.QuadraticAll.interval`：`[propext, Classical.choice, Quot.sound]`。
- `DensePrimeQuadraticInterval.lean`（1.6s），源码 SHA-256：`e8a734abb1951d12e444b9dc0c3873075285c011236c272ba0735d64c1eea0e9`。
  - `DensePrime.QuadraticInterval.rainbow`：`[propext, Classical.choice, Quot.sound]`。

只覆盖上述模块及日志中重建的依赖；不把未在本批次通过的端到端定理列为成果。


## D1219 · Colab 洁净增量（2026-12-19 08:24:30，Windows 本地时钟）

Lean 4.33.1，`DensePrimeProjectionColourProfiles`, `DensePrimeWeightedCutSums`, `DensePrimeWeightedWiring`, `DensePrimeOddIndexUnion`, `DensePrimeWeightedMatching`, `DensePrimeOddIndexCyclicBlock`, `DensePrimeOddWeightedUnit`, `DensePrimeOddSlopeCRT`, `DensePrimeOddIndexCyclicLift`, `DensePrimeOddPrimitiveTwoHole`, `DensePrimeOddSameComplete`, `DensePrimeOddTwoHoleAll` 所在批次：**39/39 passed, 39 rebuilt, 0 failed, wall=29.2s；DONE EXIT_CODE=0**。源日志 `d1219_oddclean02.log` SHA-256：`c84a56c36a2b7a81b0eb3970481b473a79735ba2c8759084eef8b8510543dbac`。

- `DensePrimeProjectionColourProfiles.lean`（2.4s），源码 SHA-256：`bfb2b0726cb722c02489ebe7c66be64e0f2c1866b2e46f82eaf610e953288b2d`。
  - `DensePrime.ProjectionColourProfiles.exact_pair`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.ProjectionColourProfiles.projected_colour`：`[propext, Quot.sound]`。
  - `DensePrime.ProjectionColourProfiles.collision_profile`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.ProjectionColourProfiles.slotResource_iff`：`[propext]`。
  - `DensePrime.ProjectionColourProfiles.colour_bits_of_projected_collision`：`[propext,  Classical.choice,  Quot.sound]`。
  - `DensePrime.ProjectionColourProfiles.slot_bits_of_projected_collision`：`[propext,  Classical.choice,  Quot.sound]`。
- `DensePrimeWeightedCutSums.lean`（2.8s），源码 SHA-256：`ff8263e6ac7bf9dae304dc91f8206315122644f48f493b7fb6e100d2b4b5ef33`。
  - `DensePrime.WeightedCutSums.first_singleton`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.WeightedCutSums.second_singleton`：`[propext, Classical.choice, Quot.sound]`。
- `DensePrimeWeightedWiring.lean`（3.1s），源码 SHA-256：`c09c3613d38a9ff6442db6de83a52cea8a0c92dc5332ef74741416698f75de59`。
  - `DensePrime.WeightedWiring.connected`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.WeightedWiring.row_slot`：`[propext, Quot.sound]`。
  - `DensePrime.WeightedWiring.col_slot`：`[propext, Quot.sound]`。
  - `DensePrime.WeightedWiring.colour_slot`：`[propext, Quot.sound]`。
- `DensePrimeOddIndexUnion.lean`（5.0s），源码 SHA-256：`19bdb773fb1c3ce471688ecfdc5f3d9819a41813d08b97cc1aeb45360a528f35`。
  - `DensePrime.OddIndexUnion.graph_matching`：`[Classical.choice]`。
  - `DensePrime.OddIndexUnion.glue`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.OddIndexUnion.extend`：`[propext, Classical.choice, Quot.sound]`。
- `DensePrimeWeightedMatching.lean`（3.4s），源码 SHA-256：`07bb1561d9bc5140d9a03227db43e1fcbbb58ed84ac99d71ba48c17f02597103`。
  - `DensePrime.WeightedMatching.rainbow_of_weighted_path`：`[propext, Classical.choice, Quot.sound]`。
- `DensePrimeOddIndexCyclicBlock.lean`（3.7s），源码 SHA-256：`e078c956d00477625e504560d5cafb8d5a7d5ee83e978c2b9da344f85bcc9570`。
  - `DensePrime.OddIndexCyclicBlock.fibre_one_hole`：`[propext, Classical.choice, Quot.sound]`。
- `DensePrimeOddWeightedUnit.lean`（2.3s），源码 SHA-256：`cb9e3322f0456652de0b94785b49abf4f309dcfa8539a1ec294c31a223c00a42`。
  - `DensePrime.OddWeightedUnit.weighted_unit_two_hole`：`[propext, Classical.choice, Quot.sound]`。
- `DensePrimeOddSlopeCRT.lean`（2.1s），源码 SHA-256：`fb1aadddfbba685198ff844054de5f3e78041ee9e23406727310756f24ffcc73`。
  - `DensePrime.OddSlopeCRT.exists_natural_slope`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.OddSlopeCRT.exists_weighted_units`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.OddSlopeCRT.primitive_nondegenerate_two_hole`：`[propext, Classical.choice, Quot.sound]`。
- `DensePrimeOddIndexCyclicLift.lean`（2.5s），源码 SHA-256：`b88d0425a8c31faf5e06595631358b664f2d0aaca1a3eec1104128f3b4d4c3dc`。
  - `DensePrime.OddIndexCyclicLift.exists_two_unused`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.OddIndexCyclicLift.cyclic_two_hole`：`[propext, Classical.choice, Quot.sound]`。
- `DensePrimeOddPrimitiveTwoHole.lean`（1.7s），源码 SHA-256：`6b7388dae748261122dec35ebb746830049d9231feb08aa92a02545857cf35a2`。
  - `DensePrime.OddPrimitiveTwoHole.either_orientation`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.OddPrimitiveTwoHole.primitive_distinct`：`[propext, Classical.choice, Quot.sound]`。
- `DensePrimeOddSameComplete.lean`（2.0s），源码 SHA-256：`a8926eda5c2adbada004392f2f37f4d4b0272779a1e8c6e4908e76b4b074273b`。
  - `DensePrime.OddSameComplete.normalized_same`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.OddSameComplete.odd_equal_unit_gap`：`[propext, Classical.choice, Quot.sound]`。
- `DensePrimeOddTwoHoleAll.lean`（2.4s），源码 SHA-256：`5d31828ed69d0ca59c69a22d95247a3476862d8d8f3f90460c340685fd3d41e8`。
  - `DensePrime.OddTwoHoleAll.primitive_all`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.OddTwoHoleAll.all_normalized`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.OddTwoHoleAll.all_two_holes`：`[propext, Classical.choice, Quot.sound]`。

只覆盖上述模块及日志中重建的依赖；不把未在本批次通过的端到端定理列为成果。


## D1219 · 防止编译退出 0 但实际引入占位公理的复验

这一点在奇半阶两洞总定理上实际出现过：第一版 39/39、退出码 0，却因商群局部类型类参数的隐式占位而在 `#print axioms` 中出现 `sorryAx`。该版本没有归档为证明。改为直接写出商群模数并移除额外的 `DecidableEq` 截面参数后，`ed5d8ec` 的 39/39 回执同时通过了公理检查。

现在可以在有原始日志和同名状态文件的目录，仅用 Python 标准库复验：

```sh
python3 lean/d1219_check_clean_receipt.py d1219_oddclean02.log --status d1219_oddclean02.log.status --theorem DensePrime.OddTwoHoleAll.all_two_holes --exact-three
```

这个脚本要求真正的 `clean=1`、重建数等于总模块数、状态与输出均为 0，检查日志中打印的**每份**公理报告都属于三条白名单、且指定定理确实打印；`--exact-three` 进一步要求指定定理恰列三条。它不把输出退出码当作证明，也不代替审核定理签名或源文件。回放有符号区间、二次包络和已修复奇半阶三份回执均接受；对照旧的 39/39 假绿日志会拒绝。源日志的 SHA-256 仍以各批次的 Windows 原始文件为准；对删去机器日志信息的副本做散列会得到不同值。


## D1219 · Colab 洁净增量（2026-12-19 08:35:46，Windows 本地时钟）

Lean 4.33.1，`DensePrimeEvenSeamChoice`, `DensePrimeEvenSameColourPairs`, `DensePrimeEvenModFourRotation`, `DensePrimeEvenClosedCarry`, `DensePrimeEvenModFourPath`, `DensePrimeZeroSeamLift`, `DensePrimeSameParityPath`, `DensePrimeEvenPairSlots`, `DensePrimeEvenTwoBlockLift`, `DensePrimeEvenModFourCoordinate`, `DensePrimeAntipodalZeroSeam`, `DensePrimeEvenModFourColours`, `DensePrimePrimeIntervalTwoHole`, `DensePrimeEvenModFourResources`, `DensePrimeOddPrimeInterval` 所在批次：**59/59 passed, 59 rebuilt, 0 failed, wall=48.3s；DONE EXIT_CODE=0**。源日志 `d1219_primeodd01.log` SHA-256：`1547aa939a5e9c32c446b2e0417a8754be89e9b393dd883207c0f7a6bd62cd74`。

- `DensePrimeEvenSeamChoice.lean`（5.4s），源码 SHA-256：`57b51849196e27307a6539e40ea6e474cf0d935a959d56b17ae7a45254b7ef7c`。
  - `DensePrime.EvenSeamChoice.even_exact`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.EvenSeamChoice.odd_exists`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.EvenSeamChoice.omitted_half_turn`：`[propext, Quot.sound]`。
  - `DensePrime.EvenSeamChoice.omitted_low_label`：`[propext, Quot.sound]`。
  - `DensePrime.EvenSeamChoice.both_high_labels`：`[propext, Classical.choice, Quot.sound]`。
- `DensePrimeEvenSameColourPairs.lean`（7.2s），源码 SHA-256：`f72bd80134a892e0ce7666cee9a349c0355ce3997f462bb3d06597c3985252e1`。
  - `DensePrime.EvenSameColourPairs.coordinate_range`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.EvenSameColourPairs.coordinate_inj`：`[propext, Quot.sound]`。
  - `DensePrime.EvenSameColourPairs.reverse_coordinate`：`[propext, Quot.sound]`。
  - `DensePrime.EvenSameColourPairs.cut`：`[propext, Classical.choice, Quot.sound]`。
- `DensePrimeEvenModFourRotation.lean`（7.2s），源码 SHA-256：`8aaced6a5cb21c7bd57cd181815b9d0291dc8f7c132a74348c2daed5c03fa7c7`。
  - `DensePrime.EvenModFourRotation.rotate_undo`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.EvenModFourRotation.undo_rotate`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.EvenModFourRotation.midpoint_formula`：`[propext, Quot.sound]`。
  - `DensePrime.EvenModFourRotation.exact_midpoints`：`[propext, Classical.choice, Quot.sound]`。
- `DensePrimeEvenClosedCarry.lean`（2.7s），源码 SHA-256：`1583521d57c5a2f7b518094ee2db890afac7c8604a53f5777d448c4719df66b9`。
  - `DensePrime.EvenClosedCarry.exact_sum`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.EvenClosedCarry.toggle`：`[propext, Classical.choice, Quot.sound]`。
- `DensePrimeEvenModFourPath.lean`（12.3s），源码 SHA-256：`52d464539fcd98d5c6b76050ce7bca9182017a9919c46fab2fc9bd6a4ad18c39`。
  - `DensePrime.EvenModFourPath.covers`：`[propext, Quot.sound]`。
  - `DensePrime.EvenModFourPath.parity_iff`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.EvenModFourPath.out_even`：`[propext, Quot.sound]`。
  - `DensePrime.EvenModFourPath.in_even`：`[propext, Quot.sound]`。
  - `DensePrime.EvenModFourPath.in_odd`：`[propext, Quot.sound]`。
  - `DensePrime.EvenModFourPath.out_odd`：`[propext, Quot.sound]`。
- `DensePrimeZeroSeamLift.lean`（3.3s），源码 SHA-256：`024fa40928f50af8ecbc83e1d97a2fc7b7be33f415ffec98eb7d405de701bc79`。
  - `DensePrime.ZeroSeamLift.lift`：`[propext, Classical.choice, Quot.sound]`。
- `DensePrimeSameParityPath.lean`（6.9s），源码 SHA-256：`10f81e6a1181ea44904352f30fe061e2247612d6a163ce9bcdaef47bcf0e7db0`。
  - `DensePrime.SameParityPath.path_bijective`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.SameParityPath.endpoints`：`[propext, Quot.sound]`。
  - `DensePrime.SameParityPath.first_block_colours`：`[propext, Quot.sound]`。
  - `DensePrime.SameParityPath.seam_colour`：`[propext, Quot.sound]`。
  - `DensePrime.SameParityPath.second_block_colours`：`[propext, Quot.sound]`。
- `DensePrimeEvenPairSlots.lean`（4.2s），源码 SHA-256：`69db0bcd225993a90c1d341980764cc9fd3fb4f110f126154fbd820491af0d71`。
  - `DensePrime.EvenPairSlots.coordinate_onto`：`[propext, Quot.sound]`。
  - `DensePrime.EvenPairSlots.valid_baseline`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.EvenPairSlots.has_singleton`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.EvenPairSlots.choose_bits`：`[propext, Classical.choice, Quot.sound]`。
- `DensePrimeEvenTwoBlockLift.lean`（4.7s），源码 SHA-256：`a9dd0f8e819ab77c2829f8a875a64a698ef98b7445aadc4ef3240f4d148ffa7e`。
  - `DensePrime.EvenTwoBlockLift.label_correct`：`[propext, Quot.sound]`。
  - `DensePrime.EvenTwoBlockLift.actual_lift`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.EvenTwoBlockLift.nonhalf`：`[propext, Classical.choice, Quot.sound]`。
- `DensePrimeEvenModFourCoordinate.lean`（6.7s），源码 SHA-256：`1a74e6bb98bc949cdd5cc81cd08ef5785d7f64f53cae2a2183debf7db767c746`。
  - `DensePrime.EvenModFourCoordinate.next_at`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.EvenModFourCoordinate.odd_colour_coordinate`：`[propext, Classical.choice, Quot.sound]`。
- `DensePrimeAntipodalZeroSeam.lean`（4.4s），源码 SHA-256：`13c6a5c7656a9371d36ecda09ebf36b0f86499991b89af90075c8ba1c8987b9e`。
  - `DensePrime.AntipodalZeroSeam.lift`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.AntipodalZeroSeam.even_distance_nonhalf`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.AntipodalZeroSeam.m_odd_even_distance`：`[propext, Classical.choice, Quot.sound]`。
- `DensePrimeEvenModFourColours.lean`（11.8s），源码 SHA-256：`22f4292b8736870595d4d66d480a39b599b3877ff8e2dee3b7d258f566fead08`。
  - `DensePrime.EvenModFourColours.coord_inv`：`[propext, Quot.sound]`。
  - `DensePrime.EvenModFourColours.odd_label`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.EvenModFourColours.even_label`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.EvenModFourColours.source_complete`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.EvenModFourColours.even_fibre`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.EvenModFourColours.oddSource_inj`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.EvenModFourColours.evenSource_inj`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.EvenModFourColours.odd_fibre`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.EvenModFourColours.odd_tag`：`[propext, Quot.sound]`。
- `DensePrimePrimeIntervalTwoHole.lean`（3.8s），源码 SHA-256：`6dff6db6319a767ef3de7801c0af6625677d3ec957b1b528eb32aace81278090`。
  - `DensePrime.PrimeIntervalTwoHole.interval_row_holes`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.PrimeIntervalTwoHole.column_holes`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.PrimeIntervalTwoHole.interval_matching`：`[propext, Classical.choice, Quot.sound]`。
- `DensePrimeEvenModFourResources.lean`（2.7s），源码 SHA-256：`2c437ad83d69729098b9941c207230a6a6ecd4c8a183e01dc71631b33189a6d4`。
  - `DensePrime.EvenModFourResources.col_has`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.EvenModFourResources.colour`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.EvenModFourResources.free_colour`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.EvenModFourResources.raw_inj`：`[]`。
- `DensePrimeOddPrimeInterval.lean`（2.0s），源码 SHA-256：`07504dca41cd0675d826942afc748d003303fdc136944fa69dbfc40cf05ad5fd`。
  - `DensePrime.OddPrimeInterval.board`：`[propext, Classical.choice, Quot.sound]`。
  - `DensePrime.OddPrimeInterval.interval`：`[propext, Classical.choice, Quot.sound]`。

只覆盖上述模块及日志中重建的依赖；不把未在本批次通过的端到端定理列为成果。

## F1219: unconditional two-hole prime interval theorem (2026-12-19)

- Target: `lean/DensePrimeTwoHoleAll.lean`. Colab `lean-cpu`, Lean 4.33.1, six parallel jobs, project `dense-prime` with `sun-main` as an extra project. Clean transitive-closure replay: **90/90 passed, 90 rebuilt, 0 failed, 95.6 s; exit 0**.
- `DensePrime.twoHole_all_primes`: every prime \(p\ge7\), every admissible interval of \(p-3\) nonzero residue classes and every set of \(p-3\) nonzero columns admit a bijection with distinct products. The interval condition is `r+(p-3) ≤ p-1`. The result does not assume a matching or an unverified classification.
- `DensePrime.twoHole_allowed_ratio`: the two omitted rows may more generally have ratio \(-1,2,2^{-1}\); the distinct omitted columns are unrestricted. This is not a claim about two arbitrary omitted rows.
- Both declarations printed exactly `[propext, Classical.choice, Quot.sound]`. The independent receipt checker accepted all **273** axiom reports in the complete log (support lemmas may use fewer standard axioms).
- Checked source SHA-256 (final module, LF bytes): `980f132ef32ef7fd5ace6c6c67dddab4680b895597d64271e957db3cb3ae9e58`. Original log SHA-256: `9fcd478c552e4bd4da43de8b7666647f49f218549279e55fb180aad7f8e2dad9`. Status SHA-256: `32cd966478d04826f64193b6bae0ffae63775e3b50af99528a4e8d96b54497eb`.
- The original evidence is stored without Git line-ending conversion in `lean/F1219_TWO_HOLE_CLEAN_RECEIPT.zip` (SHA-256 `a9157278ebdf8d26aa848da40114a001153e8bbd40d648b4ecd49c8730af67f6`). Extract and run in the same directory:

```text
python d1219_check_clean_receipt.py f1219_twohole_clean.log --status f1219_twohole_clean.log.status --theorem DensePrime.twoHole_all_primes --theorem DensePrime.twoHole_allowed_ratio --exact-three
```

## F1219: unconditional linear modulus envelope (2026-12-19)

- **Theorem:** for every integer offset, every width k ≥ 16,000, every integer modulus d > 64k, and any k distinct unit columns, a translated interval consisting entirely of units has a bijective matching whose k products are distinct modulo d. No primality hypothesis, no external matching assumption, no supplied certificate.
- Target: lean/DensePrimeLinearEnvelope.lean. The prime case uses a discrete two-coordinate counting argument: divide the dominant coordinate into bins of shortest-direction length L; determinants within each bin have span at most kL+L². The resulting column-load bound is 351/10000 of k(k−1), enough for the finite clique matching theorem. In the composite case, any interval of k units already forces minFac(d)>k and therefore d>(k−1)².
- Colab lean-cpu; Lean 4.33.1; dense-prime with sun-main; six jobs; clean replay **27/27 passed, 27 rebuilt, 0 failed, wall 27.6 s; exit 0**. The independent checker accepted 58 axiom reports. The declarations DensePrime.LinearEnvelope.rainbow, DensePrime.LinearEnvelope.rainbow_prime, and DensePrime.LinearLattice.fibre_bins each printed precisely [propext, Classical.choice, Quot.sound].
- Raw byte-preserving receipt bundle: lean/F1219_LINEAR_CLEAN_RECEIPT.zip. Upon extraction, verify with:
    
    python d1219_check_clean_receipt.py f1219_linear_clean.log --status f1219_linear_clean.log.status --theorem DensePrime.LinearEnvelope.rainbow --theorem DensePrime.LinearEnvelope.rainbow_prime --theorem DensePrime.LinearLattice.fibre_bins --exact-three

- SHA-256 DensePrimeLinearEnvelope.lean: c50bfcb669771ffc4762e53738f3b0aecc4550c30e20b132e5147ea629544b89
- SHA-256 f1219_linear_clean.log: e6566703dbce44e94568ec3657a06d8a17336d64df2a62b2e282dfa40450cbb1
- SHA-256 f1219_linear_clean.log.status: d870d9d87857239217997a68850a6f391f482cfbd21e8088f307683ca2938dca
- SHA-256 F1219_LINEAR_CLEAN_RECEIPT.zip: e01f4bfa9492ba4070e69522ebad0d93f15a7dce59381c8e82990b36edec6ae1
