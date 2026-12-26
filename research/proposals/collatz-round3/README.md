# Collatz 第三辑 · 从可检验的局部计数到周期点有界

Esythium　·　[Collatz 研究台](https://www.goldbach.tech/problems/collatz/)　·　[第一辑](https://github.com/Esythium/goldbach-proofs/blob/7c9445915fd4044de47845618328794ee011cdc7/research/proposals/collatz-recurrence/README.md)　·　[第二辑](https://github.com/Esythium/goldbach-proofs/blob/78528389d5f31d1c777a723d104c9e9d1c816068/research/proposals/collatz-round2/README.md)

这份导读配套 173 个研究任务。其中 164 个给出纸面推导，含带前提的命题和只证明双向归约的命题。另有 9 个要求独立判断的开放问题。研究台的接收与形式化状态以各题页面为准。

全文用快捷步 $T$，偶数减半，奇数 $x$ 变为 $(3x+1)/2$。使用其他时钟时会重新说明。这里的 $F_3$ 表示所有正周期点具有共同上界。它允许有限多个非平凡圈，也没有排除无限不重复轨道。

## 从哪里开始

如果希望直接研究 $F_3$，可从下表选择一种观测量。证明等价只会把问题转移到另一侧。要得到无条件的周期点界，还得独立攻下相应估计。实验证实某些参数、固定任意一个窗口或者在松弛模型中取得反例，都需按各题量词判断能推出什么。

| 路线与入口 | 真正要控制的量 | 对 $F_3$ 的作用 |
|---|---|---|
| [高处有理校正](guides/scale_extra.md#scale-rational-correction) | 每个充分高的截断能否同时消去奇步加项并保持任意给定的相对精度 | 分母不受限时等价 |
| [稀疏高度窗](guides/scale_extra.md#scale-sparse-windows) | 同一组有理值的分母在任意晚的高度窗内通过检验 | 等价于周期点有界且每条正轨道最终重复 |
| [双侧整数筛](guides/cross.md#cross-periodic) | 较小端为全段最低点、两端相差至多一倍且通过半径筛选的简单段有无统一时长截断 | 充分条件，另有开弧后果 |
| [循环字](guides/integer.md#integer-criterion) | 旋转分子之间的公因数平均 | 等价 |
| [移动短窗](guides/inverse.md#inverse-window-criterion) | 每段位长选一天，所有短窗同时稀疏 | 等价 |
| [前缀首入](guides/census.md#census-sparse-cutoff) | 每段只选一行和一个奇前缀检查计数 | 等价 |
| [平均首入](guides/census_plus.md#census-mean-cutoff) | 按行累积各前缀中的最小对数计数 | 等价 |
| [首达弧](guides/bridge.md#bridge-mass-cutoff) | 用真实首达弧的相位总权检测闭合 | 等价 |
| [二元着色](guides/trace.md#trace-integer-threshold) | 稀疏异色层中的着色总数 | 等价 |
| [对数相位](guides/drift.md#drift-cutoff) | 整圈奇点在近共振频率上的振幅总和 | 等价 |
| [相邻起点](guides/image.md#image-lag-census) | 比较固定日期平移前后的相遇标记 | 等价 |
| [路径交换](guides/fourth.md#fourth-window-bridge) | 交换两条路径的前半段后，各自保留原末点的比例 | 等价 |
| [双端低弧](guides/peak.md#peak-guard-bridge) | 经有理逼近检验的开弧峰高 | 充分条件 |
| [缩首奇弧](guides/arc.md#arc-lift-finiteness) | 严格新低点足够高时，互异奇弧能否统一满足预算不等式 | 充分条件 |
| [简单段](guides/escape.md#escape-floor-cycles) | 一端最低、两端高度比至多为 4 时的时长上界 | 另用单侧对数下界 |
| [访客配对](guides/basin.md#basin-pair-criterion) | 同日相遇率的一致正下界 | 在逐目标极限假设下，等价于周期点有界且每条正轨道最终重复 |

## 全辑索引

| 数学导读 | 任务数 | 开放目标 |
|---|---:|---:|
| [同步舍入与有限容差](guides/balance.md) | 2 | 0 |
| [高处的有理校正、会合时间和稀疏高度窗](guides/scale_extra.md) | 3 | 0 |
| [短带、开弧与周期点](guides/cross.md) | 5 | 0 |
| [旋转分子的公因数与正整数周期](guides/integer.md) | 4 | 0 |
| [约分分母、余数计数与真实整数回返](guides/integer_plus.md) | 7 | 0 |
| [逆间距与短窗里的同步前驱](guides/inverse.md) | 2 | 0 |
| [逆间距的分布与局部重数](guides/inverse_plus.md) | 12 | 0 |
| [从硬截断到几何加权的逆路径检验](guides/inverse_extra.md) | 3 | 1 |
| [首入计数的二进制前缀与稀疏对角判据](guides/census.md) | 3 | 0 |
| [首入计数的平均判据、前缀比较与终点覆盖](guides/census_plus.md) | 11 | 1 |
| [由真实首达弧到周期点有界](guides/bridge.md) | 5 | 0 |
| [开弧的错位、闭表的相位与重抽的代价](guides/bridge_plus.md) | 10 | 1 |
| [同一末点上的多条首达弧](guides/bridge_extra.md) | 1 | 0 |
| [相邻轨道的相遇日期与连续起点的奇步数](guides/image.md) | 4 | 1 |
| [真实相遇、首达日期与连续起点窗口](guides/image_plus.md) | 10 | 0 |
| [正整数回返与二元着色](guides/trace.md) | 4 | 0 |
| [用着色和回返日期读取有限圈](guides/trace_plus.md) | 8 | 0 |
| [正整数周期的乘性漂移与近共振频率](guides/drift.md) | 4 | 0 |
| [正周期点的对数相位、整圈检测与误差传播](guides/drift_plus.md) | 9 | 1 |
| [从首入奇偶字的四角计数到周期点有界](guides/fourth.md) | 5 | 0 |
| [真实截断路径与四次矩模型的边界](guides/fourth_plus.md) | 7 | 0 |
| [奇弧上的低点、重放和预测](guides/arc.md) | 5 | 0 |
| [奇弧的重放与整数分离](guides/arc_plus.md) | 10 | 1 |
| [从两个最低点到开弧的峰高问题](guides/peak.md) | 4 | 0 |
| [真弧峰高的补充命题](guides/peak_plus.md) | 8 | 2 |
| [无重复轨道在同一高度带的访问次数](guides/band_extra.md) | 2 | 1 |
| [同一高度带两次访问之间能隔多久](guides/escape.md) | 4 | 0 |
| [简单段的两个方向与异步会合](guides/escape_plus.md) | 8 | 0 |
| [高位会合的时钟误差](guides/escape_extra.md) | 1 | 0 |
| [两名访客能否在同一天相遇](guides/basin.md) | 4 | 0 |
| [从相邻起点到全体有序对](guides/basin_plus.md) | 6 | 0 |
| [同日相遇的有限覆盖与移动目标](guides/basin_extra.md) | 1 | 0 |
| [首次进入一个目标集的整表估计](guides/affine_extra.md) | 1 | 0 |

## 阅读与复核

每份导读包含中文题面、英文题面、起步建议和 Lean 目标。先按题面核对定义，再查推导中的常数和前提。Lean 目标统一以 Mathlib 为环境，不含证明体。代码中的命题类型与纸面论证应分别核查。

纸面推导和问题由 Esythium 的研究项目借助模型整理并交叉复核，尚未经过外部同行评审。带编号的题目链接用于定位研究台记录，目录本身不表示网站已经判定真伪。复用的前两辑和其他公开结果保留原有适用范围。

These notes accompany proof and research tasks on the Collatz desk. The Lean sections display goals only. An equivalence or a conditional reduction alone does not establish boundedness of all positive periodic points.
