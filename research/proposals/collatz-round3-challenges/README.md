# Collatz · 第三辑补卷

这里收录 20 个开放挑战和 1 个有证明思路的计数判据。各题均给出独立声明。部分挑战与 F₃ 等价，提供不同的研究入口，不能把它们视为互相独立的猜想。F₃ 只要求全部正整数周期点有统一上界，并不排除有限多个非平凡圈或逃逸轨道。

The 20 challenges are open. Several are equivalent to boundedness of positive periodic points (F₃). The additional counting criterion has a proof outline. The Lean expressions below specify goals only.

[第三辑普通题导读](https://github.com/Esythium/goldbach-proofs/tree/d85e26421826c4ab355f571fb1e00c24cccb9165/research/proposals/collatz-round3) · [Collatz 分站](https://www.goldbach.tech/problems/collatz/)

| 类型 | 研究问题 | 题号 |
|---|---|---|
| 挑战 · 开放 | [F₃ 原命题的直接交卷入口](guides/entry.md#f3-periodic-bound) | `L-collatz-f3-periodic-bound` |
| 挑战 · 开放 | [首个异常步与严格新低点之间的统一估计](guides/arc.md#arc-lift-record) | `L-collatz-arc-lift-record` |
| 普通 · 计数判据 | [每行只查线性多个起点的归零判据](guides/balance.md#balance-extinction-count) | `L-collatz-balance-extinction-count` |
| 挑战 · 开放 | [高处起点按真实奇偶驱动的第二整数永不归零](guides/balance.md#balance-survival) | `L-collatz-balance-survival` |
| 挑战 · 开放 | [能否在所有有限截断上统一改进二分之一](guides/balance.md#balance-uniform-slack) | `L-collatz-balance-uniform-slack` |
| 挑战 · 开放 | [全体起点对的同日相遇率能否逼近一半](guides/basin_plus.md#basin-global-half) | `L-collatz-basin-global-half` |
| 挑战 · 开放 | [每个奇单位目标的访客中都有统一比例可以同日相遇吗](guides/basin.md#basin-uniform-pairs) | `L-collatz-basin-uniform-pairs` |
| 挑战 · 开放 | [所有真实首达弧的相位总权是否一致趋零](guides/bridge.md#bridge-vanishing) | `L-collatz-bridge-vanishing` |
| 挑战 · 开放 | [求证首入对角计数的 20/19 临界上界](guides/census.md#census-critical-bound) | `L-collatz-census-critical-bound` |
| 挑战 · 开放 | [求证一个奇前缀上的 1/19 稀疏首入界](guides/census.md#census-sparse-bound) | `L-collatz-census-sparse-bound` |
| 挑战 · 开放 | [双侧整数筛选后是否还会出现任意长的真轨道段](guides/cross.md#cross-cutoff) | `L-collatz-cross-cutoff` |
| 挑战 · 开放 | [有限盒奇末点在近共振频率上的一致小阶](guides/drift.md#drift-resonance) | `L-collatz-drift-resonance` |
| 挑战 · 开放 | [一端最低且两端相近的简单段是否有统一时长界](guides/escape.md#escape-floor-span) | `L-collatz-escape-floor-span` |
| 挑战 · 开放 | [任意两条有限简单支首次会合的奇输入数差](guides/escape_plus.md#escape-fork-uniform) | `L-collatz-escape-fork-uniform` |
| 挑战 · 开放 | [全体真实首入路径在一个窗口内能否保留足够多的末点](guides/fourth.md#fourth-window-floor) | `L-collatz-fourth-window-floor` |
| 挑战 · 开放 | [相邻相遇记录在固定日期平移下的稀疏变化](guides/image.md#image-lag-sparsity) | `L-collatz-image-lag-sparsity` |
| 挑战 · 开放 | [非整数层的大平均能否只出现在有界最短周期上](guides/integer_plus.md#integer-small-q) | `L-collatz-integer-small-q` |
| 挑战 · 开放 | [旋转分子公因数和的统一加性界](guides/integer.md#integer-uniform) | `L-collatz-integer-uniform` |
| 挑战 · 开放 | [一段位长中能否找到处处稀疏的一天](guides/inverse.md#inverse-window-sparsity) | `L-collatz-inverse-window-sparsity` |
| 挑战 · 开放 | [通过有理数检验的双端低弧是否有统一峰界](guides/peak.md#peak-guard-height) | `L-collatz-peak-guard-height` |
| 挑战 · 开放 | [平方根条异色边的统一倍数上界](guides/trace.md#trace-sparse-shell) | `L-collatz-trace-sparse-shell` |
