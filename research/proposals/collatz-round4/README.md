# Collatz · 第四辑

[分站](https://www.goldbach.tech/problems/collatz/?lang=zh) · [第三辑补卷](https://github.com/Esythium/goldbach-proofs/tree/67c479d65c0dc4366e07cb84175a23fd45e50431/research/proposals/collatz-round3-challenges) · [一阶标签的有限算例与复算代码](examples.md)

本辑有 8 道带纸面证明思路的普通题和 8 道开放挑战。每页包括中英文题面、研究提示、相关成果和 Lean 目标。导读中列出的 Lean 表达式只指定要形式化的命题。题目的最新解答状态以分站为准。

**F₃** 表示全体正周期点有共同上界。快捷映射在偶数处减半，在奇数处取 $(3x+1)/2$。有界性容许有限多个非平凡圈，也不排除逃逸轨道。本辑的六次方界、交换比例、有理校正、共同密度、前缀均值、总变差和双素数命中这 7 道开放挑战均经归约通向同一个 F₃。归约的证据分别标在各页。FC6 单独考察非整有理圈能否被一阶读数检出。

Eight problems have paper arguments. Eight are open challenges at the time of writing. Seven challenges offer different formulations of boundedness of positive periodic points. FC6 is a separate detection problem. These notes do not claim a proof of the Collatz conjecture.

| 类型 | 题目 | 分站题号 |
|---|---|---|
| 普通 · 附证明思路 | [任意高处区间内的固定错位与相位总权](guides/bridge-interval-mass.md) | `L-collatz-bridge-interval-mass` |
| 普通 · 附证明思路 | [同一奇数中心的双向变长窗口](guides/arc-bilateral-stops.md) | `L-collatz-arc-bilateral-stops` |
| 普通 · 附证明思路 | [对数阶奇偶标签读数恢复整个分母](guides/integer-tag-recovery.md) | `L-collatz-integer-tag-recovery` |
| 普通 · 附证明思路 | [一阶筛选漏掉素因子时的移位秩](guides/integer-hidden-rank.md) | `L-collatz-integer-hidden-rank` |
| 普通 · 附证明思路 | [两枚素数共同命中中心的误差和周期判据](guides/arc-prime-pair-test.md) | `L-collatz-arc-prime-pair-test` |
| 普通 · 附证明思路 | [不等距抽样的整性判据与严格进位间隙](guides/integer-block-gap.md) | `L-collatz-integer-block-gap` |
| 普通 · 附证明思路 | [几何逆树在增长深度上的一致二阶展开](guides/inverse-quadratic-depth.md) | `L-collatz-inverse-quadratic-depth` |
| 普通 · 附证明思路 | [余类表有未知整表错误时恢复真弧中心](guides/arc-resilient-histograms.md) | `L-collatz-arc-resilient-histograms` |
| 挑战 · 开放 | [一阶奇偶观测能检出每个非整数有理圈吗](guides/integer-single-tag.md) | `L-collatz-integer-single-tag` |
| 挑战 · 开放 | [本原真圈的奇步数六次方与最低点](guides/peak-primitive-sixth.md) | `L-collatz-peak-primitive-sixth` |
| 挑战 · 开放 | [两次前缀交换共同保留首入的比例](guides/fourth-swap-density.md) | `L-collatz-fourth-swap-density` |
| 挑战 · 开放 | [在高处用有理值函数精确消去加法项](guides/scale-rational-tail.md) | `L-collatz-scale-rational-tail` |
| 挑战 · 开放 | [所有周期目标能否共用一个前驱密度下界](guides/basin-common-density.md) | `L-collatz-basin-common-density` |
| 挑战 · 开放 | [首入计数在最优前缀下的全行均值](guides/census-prefix-mean.md) | `L-collatz-census-prefix-mean` |
| 挑战 · 开放 | [从第三步起相邻相遇次数的总变差](guides/image-variation-bound.md) | `L-collatz-image-variation-bound` |
| 挑战 · 开放 | [大高度真弧的双素数中心命中会少于一半吗](guides/arc-prime-pair-floor.md) | `L-collatz-arc-prime-pair-floor` |

## 研究入口

- 要试 FC6，可先复算 [4 个通过总和检查的样本](examples.md)，再看 [秩约束](guides/integer-hidden-rank.md) 如何限制素数因子。
- 要试 [六次方界](guides/peak-primitive-sixth.md)，可从最低点与整圈对数缝隙入手。圈长只计首次返回。
- [双素数判据](guides/arc-prime-pair-test.md) 只需每对的一个命中位。[抗错恢复](guides/arc-resilient-histograms.md) 观察整张表，使用不同尺度，能在部分表损坏时恢复所有坐标。
