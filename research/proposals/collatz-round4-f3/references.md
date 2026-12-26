# 原题、已验收结果与证据范围

[题册](cards.md) · [普通数学推导](proofs.md)

正整数周期点有界性采用 [F₃ 原题](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-f3-periodic-bound#roadmap) 的量词。下列原题由 Esythium 发布。各原题的条件在相应导读中列出。新推导在本册中单列，原有导读仅说明题目来源。

| 方向 | 原题 | 固定版导读 |
| --- | --- | --- |
| 时间标号 | [escape-floor-span](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-escape-floor-span#roadmap) | [原始定义](https://github.com/Esythium/goldbach-proofs/blob/67c479d65c0dc4366e07cb84175a23fd45e50431/research/proposals/collatz-round3-challenges/guides/escape.md#escape-floor-span) |
| 会合校正 | [escape-fork-uniform](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-escape-fork-uniform#roadmap) | [原始定义](https://github.com/Esythium/goldbach-proofs/blob/67c479d65c0dc4366e07cb84175a23fd45e50431/research/proposals/collatz-round3-challenges/guides/escape_plus.md#escape-fork-uniform) |
| 双侧筛选 | [cross-cutoff](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-cross-cutoff#roadmap) | [原始定义](https://github.com/Esythium/goldbach-proofs/blob/67c479d65c0dc4366e07cb84175a23fd45e50431/research/proposals/collatz-round3-challenges/guides/cross.md#cross-cutoff) |
| 峰高总和 | [peak-guard-height](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-peak-guard-height#roadmap) | [原始定义](https://github.com/Esythium/goldbach-proofs/blob/67c479d65c0dc4366e07cb84175a23fd45e50431/research/proposals/collatz-round3-challenges/guides/peak.md#peak-guard-height) |
| 奇弧提升 | [arc-lift-record](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-arc-lift-record#roadmap) | [原始定义](https://github.com/Esythium/goldbach-proofs/blob/67c479d65c0dc4366e07cb84175a23fd45e50431/research/proposals/collatz-round3-challenges/guides/arc.md#arc-lift-record) |
| 相位总权 | [bridge-vanishing](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-bridge-vanishing#roadmap) | [原始定义](https://github.com/Esythium/goldbach-proofs/blob/67c479d65c0dc4366e07cb84175a23fd45e50431/research/proposals/collatz-round3-challenges/guides/bridge.md#bridge-vanishing) |
| 互异路径工具 | [escape-high-error](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-escape-high-error#roadmap) | [原始定义](https://github.com/Esythium/goldbach-proofs/blob/d85e26421826c4ab355f571fb1e00c24cccb9165/research/proposals/collatz-round3/guides/escape_extra.md#escape-high-error) |

## 已核对的相关结果

所列代码沿用公开结果对应的固定提交。作者栏为原记录的贡献者账号。接收范围以各自定理的实际声明为准。部分计数工具只在证明文件内部出现，使用时需另行给出所需声明及推导。

| 相关源码 | 贡献者 | 可复用的内容或边界 |
| --- | --- | --- |
| [EscapeHighError](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/2597595995fb4cbf22ad958b91d2086e5bd80167/lean/Conjectures/Collatz/EscapeHighError.lean) | jinyouzhi | 互异轨道的二进区间计数，局部引理的范围不含末日 |
| [CrossPeriodic](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ae291241cba089c097e8f0750df098444751ae4c/lean/Conjectures/Collatz/CrossPeriodic.lean) | chorispora | 从最低点切去最后一步后的半径筛选 |
| [CrossEnvelope](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/44febb303a4c7166e5819281c2a61f16aca72288/lean/Conjectures/Collatz/CrossEnvelope.lean) | jinyouzhi | 取整数分母倍数时的半径估计 |
| [PeakGuardBridge](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/98307599c6452620225198d6df31783b67319c45/lean/Conjectures/Collatz/PeakGuardBridge.lean) | irosphis | 互异开弧计数与原逐段条件的充分性 |
| [PeakTwoLows](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/b865dc59b3a91e796b55bf7215b866fbbfbc2f96/lean/Conjectures/Collatz/PeakTwoLows.lean) | hsy991008 | 最低与次低点、奇步分配及分母筛选 |
| [ArcLiftBudget](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/5cb1497cb3da45b02340590839e0ece04e5210d2/lean/Conjectures/Collatz/ArcLiftBudget.lean) | qubyyang | 原首点提升弧的上下界 |
| [ArcLiftFiniteness](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/61496b8ab0ecbff7551a8406d88aff84a3d90051/lean/Conjectures/Collatz/ArcLiftFiniteness.lean) | qubyyang | 以同后继替换圈首点的归约 |
| [BridgeMassCutoff](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/87f5c5f1522ccd2bdf99420a3ac9b409b8c15483/lean/Conjectures/Collatz/BridgeMassCutoff.lean) | newkingbol | 旧精度下固定二分之一门槛 |
| [BridgeTailSieve](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/57d846f425398b34c7f387ae49b2ae05f8991754/lean/Conjectures/Collatz/BridgeTailSieve.lean) | newkingbol | 非零错位的平方倒数尾界 |
| [BridgeArcDecoder](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/5ff05e3a8cbc205449feecd6b82907a6d20c2835/lean/Conjectures/Collatz/BridgeArcDecoder.lean) | newkingbol | 从相位与同余信息识别首达记录 |
| [BridgeOffsetBudget](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/32c3fc613285806a469320ffd88627c76231e265/lean/Conjectures/Collatz/BridgeOffsetBudget.lean) | ghost7blache | 只靠固定错位给出的高度约束 |
| [BridgeArcFamily](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/86fc9fde838b557768ce66a861d90c442e44f48a/lean/Conjectures/Collatz/BridgeArcFamily.lean) | qubyyang | 任意多位吻合仍能有大错位 |

[Simons 与 de Weger，版本 1.44，引理 12](https://math.deweger.net/papers/%5B35a%5DSidW-3n%2B1-v1.44%5B2010%5D.pdf#page=10) 只用于解释旧的二十次幂估计为何足够。新判据不以该引理为假设。

## 有限检查的解释

图上校正的最优值用独立的整数差分约束可行性检验对照。最低端公式测试了满足两段切口条件的 3,177 个小型部分函数图。会合公式测试了至多 4 点的全部 10,552 个图与零一费用组合，另抽查 38,400 个组合。原映射的窗口取 1 至 128。小图测试不证明全参数定理。

按双侧半径完整枚举长度 1 至 32 的 1,258 条入选段。10 条超过回访上限，最长为 9 步。峰高题按起点至 4,096 找到 6 条入选弧，另以 8 个窗口作有限区间递推。数值比较中 871 到 797 的弧峰为 95,498，有 22 个奇输入。

按真实奇步枚举起点至 1,000,000 的所有提升弧，首次低于允许区间或出现重复即停止。15,432 条合格弧中，原式的违例为 (5,1)、(109,23)、(253,61)、(285,61)、(381,91)，新阈值只在 (5,1) 失守。首达相位检查覆盖 h≤16,383 的 4,075 条记录，单位错位实例包括 (h,x)=(7,9)、(11,19)、(47,73)。整数筛选用精确整数，对数数值用 52 位十进制精度，数值例子只作检验。
