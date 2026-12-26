# 正整数回返与二元着色

[全辑索引](../README.md) · [用着色和回返日期读取有限圈](trace_plus.md)

本页列出数学题面和研究提示。折叠的 Lean 部分是需要证明的命题类型。条件定理只证明显式前提下的结论。

- [恰好 r 条异色边的精确变换](#trace-color-transform)　数学推导
- [不变子集生成函数夹住异色边计数](#trace-shell-squeeze)　数学推导
- [次线性异色边的精确整数门槛](#trace-integer-threshold)　等价定理
- [任意最小间隔的日期差回返检验](#trace-pair-sampling)　等价定理

## 为什么只数异色边

在正整数上取快捷映射，偶数减半，奇数 $x$ 变为 $(3x+1)/2$。正整数轨道回到自身就构成一个圈。每只圈按最短正周期取一周，循环移位只计一次。$F_3$ 表示正周期点存在统一上界，等价于只有有限多只本原圈。它容许非平凡圈，也不裁决逃逸。

对非负整数 n 定义
$$
V_n=\{3,\dots,6n+2\},\quad E_n=\{x\in V_n:T(x)\le6n+2\},\quad m=|E_n|=5n .
$$
上下文固定 n 时略去下标。给 V 的 $6n$ 个点自由选黑白，2 固定白色。凡 $x\in E$ 都比较 $x,Tx$，特别是 $4\to2$ 也算。没有保留出边的 n 个点仍要着色。令 $H(n,r)$ 为恰有 r 条异色边的着色数，$B(n,r)=2^n\binom mr$ 是把每条边的异色指标当作独立公平比特所得的参照数。$B$ 始终只是比较基准。记
$$
I_n=\{S\subseteq E_n:T(S)=S\},\qquad Z_n(z)=\sum_{S\in I_n} z^{|S|}.
$$
令 $c_n$ 为全部顶点都落在 V 的本原圈数。不变集恰为这些圈的任意并，空集也计入，故 $Z_n(1)=2^{c_n}$。平凡圈 $1,2$ 已排除。矩阵 P 的下标集取 V，$P_{xy}=1_{Tx=y}$，离开 V 的行全零。回返时间只取正数。日期差一题另外指定只截起点。

## trace-color-transform

**恰好 r 条异色边的精确变换**　数学推导　[L-collatz-trace-color-transform](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-trace-color-transform)

快捷步 T 将偶数减半，奇数 x 送到 (3x+1)/2。取 V={3,…,6n+2}，E={x∈V | T(x)≤6n+2}。给 V 任意二元着色，2 固定为白色。H(n,r) 数恰有 r 个 x∈E 与 T(x) 不同色的着色。对任意非负整数 n 和 0≤r≤5n，证明 H(n,r) 等于 2ⁿ 乘以下列各项的和。取遍所有满足 T(S)=S 的子集 S⊆E，再取 j=0,…,r，各项为 (−1)ʲ·C(|S|,j)·C(5n−|S|,r−j)，其中 C 为二项式系数，C(a,b) 在 b&gt;a 时取零。

<details><summary>English statement and starting points</summary>

Let T halve even inputs and send odd x to (3x+1)/2. Put V={3,…,6n+2} and E={x∈V | T(x)≤6n+2}. Color V with two colors and fix 2 as white. Let H(n,r) count colorings for which exactly r inputs x in E differ in color from T(x). For integers n≥0 and 0≤r≤5n, prove that H(n,r) equals 2ⁿ times the sum of (−1)ʲ C(|S|,j) C(5n−|S|,r−j) over S⊆E with T(S)=S and j=0,…,r. A binomial coefficient C(a,b) is zero for b&gt;a.

Use the elementary sign expansion. Prescribe a set of r disagreeing edges, write its indicator as a product, and average over the vertex colors. Show why parity at the selected sources eliminates branches and edges ending at 2. A full derivation must recover the binomial factors and 2ⁿ for the shell comparison. A refutation requires distinct exact counts on the stated graph. Adding a free vertex only tests a boundary convention.

</details>

**如何着手**　纸笔推导从独立的正负号开始。给任一 r 元边集规定异色，其他边规定同色，把事件的指标写成乘积并展开。先求对全部颜色的平均，再检验能留下贡献的边集。每个入选源只有一条出边，须证明入度奇偶条件排除了通往 2 的边和树枝。交付应包含二项系数与系数 2ⁿ 的完整推导，供精确分层比较调用。反例须有原图上全体着色的确切计数和右侧的不同值，有额外自由顶点的图只能查出边界错误。

**纸面推导**

偶源从 4 到 $6n+2$ 共 $3n$ 个，奇源从 3 到 $4n+1$ 共 $2n$ 个。各点 $x\in V$ 独立均匀取符号 $\sigma_x=\pm1$，另置 $\sigma_2=1$。给定 $R\subseteq E$，异色边恰为 R 的概率等于
$$
2^{-m}\mathbb E\prod_{x\in E}\bigl(1+(-1)^{1_{x\in R}}\sigma_x\sigma_{Tx}\bigr).
$$
展开后选第二项的源集记为 S。其平均不为零当且仅当 V 上每个顶点的总出现次数为偶数。尤其每个 $x\in S$ 已作为源出现一次，故至少有一条所选边进入 x。所选边总数正好 $|S|$，所以每个这样的 x 恰收一条，其他点包括 2 一条也不收。这等价于 $T(S)=S$，逆向用有限集上的满射为双射。于是该项平均为 $(-1)^{|R\cap S|}$。对 $|R|=r$ 求和，交的大小为 j 的选择数就是两个二项式系数之积。最后乘 $2^{6n}$ 恢复计数，得到 $2^{6n-m}=2^n$。空图给 1。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → Finset ℕ := fun n => Finset.Icc 3 (6 * n + 2); let E : ℕ → Finset ℕ := fun n => (V n).filter (fun x => T x ≤ 6 * n + 2); let h : ℕ → Finset ℕ → ℕ := fun n s => ((E n).filter (fun x => ¬ (x ∈ s ↔ T x ∈ s))).card; let H : ℕ → ℕ → ℕ := fun n r => ((V n).powerset.filter (fun s => h n s = r)).card; let I : ℕ → Finset (Finset ℕ) := fun n => (E n).powerset.filter (fun s => s.image T = s); ∀ n r : ℕ, r ≤ 5 * n → (H n r : ℝ) = (2 : ℝ) ^ n * (∑ s ∈ I n, ∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ j * (Nat.choose s.card j : ℝ) * (Nat.choose (5 * n - s.card) (r - j) : ℝ)))
~~~

</details>

## trace-shell-squeeze

**不变子集生成函数夹住异色边计数**　数学推导　[L-collatz-trace-shell-squeeze](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-trace-shell-squeeze)

快捷步 T 将偶数减半，奇数 x 送到 (3x+1)/2。取 V={3,…,6n+2}，E={x∈V | T(x)≤6n+2}。给 V 任意二元着色，2 固定为白色。H(n,r) 数恰有 r 个 x∈E 与 T(x) 不同色的着色。记 Zₙ(z) 为所有满足 T(S)=S 的 S⊆E 上 z 的 |S| 次幂之和，含空集。证明存在正整数 N，使 n≥N 和整数 0≤4r≤5n 时，令 p=r/(5n)，就有 Zₙ(1−3p)≤H(n,r)/(2ⁿ C(5n,r))≤Zₙ(1−2p)，其中 C 表示二项式系数。

<details><summary>English statement and starting points</summary>

Let T halve even inputs and send odd x to (3x+1)/2. Put V={3,…,6n+2} and E={x∈V | T(x)≤6n+2}. Color V with two colors and fix 2 as white. Let H(n,r) count colorings for which exactly r inputs x in E differ in color from T(x). Let Zₙ(z) sum z raised to |S| over S⊆E satisfying T(S)=S, including the empty set. Prove that for some positive integer N and every n≥N and integer r with 0≤4r≤5n, writing p=r/(5n), one has Zₙ(1−3p)≤H(n,r)/(2ⁿ C(5n,r))≤Zₙ(1−2p). Here C denotes a binomial coefficient.

Start with the finite color transform. After division by C(5n,r), each summand is the mean of a product sampled without replacement. Bound every support size by periodic point sparsity before inducting on the ratios in the three-term recurrence. A uniform two-sided estimate feeds the sparse disagreement criterion. Refutation requires violations at arbitrarily large n in the actual graph. A negative term for an arbitrary large set only shows the need for size control.

</details>

**如何着手**　从着色变换的纸笔恒等式出发，把每项除以 C(5n,r)，视作无放回抽取若干个正负号的乘积均值。先用周期点计数证明每个参与的集合都足够小，再从三项递推归纳相邻均值的上下界。比值下界必须同时适用于全部 r 和全部集合。交付这一比较即可用于次线性失配判据。反驳要在任意大的原图上违背一侧，抽象大集合上的负项只能指出不能省略大小限制。

**纸面推导**

先给出不依赖 F₃ 的大小控制。设 $P(X)$ 是 $[1,X]$ 中的正周期点数。$T^t$ 在所有周期点上单射，因为两个周期点有充分大的共同回返时刻，可在合流之后再走至该时刻。固定正整数 t，若前 t 步有 k 个奇输入，则 $T^t x=3^k x/2^t+O_t(1)$，由两分支递推即得。$k\le 3t/5$ 的周期点由单射至多有 $(3^{3/5}/2)^t X+O_t(1)$ 个。

任一长 t 奇偶字的起点至多占一个模 $2^t$ 的类。事实上两起点同字时，终值差是初差的 $3^k/2^t$ 倍。其余高奇重字数至多 $(1+3/2)^t/(3/2)^{3t/5}$，这是用 $(3/2)^k$ 给全部字加权。故
$$
\limsup_{X\to\infty}\frac{P(X)}X
\le (3^{3/5}/2)^t+\bigl((5/4)/(3/2)^{3/5}\bigr)^t .
$$
两底都小于 1。令 t 增大，得 $P(X)=o(X)$。每个 $S\in I_n$ 上 T 是置换，所以 $|S|\le P(6n+2)=o(m)$ 同时成立。

现在从 m 个符号中无放回有序抽取 a 个，其中总体恰有 r 个负号。前 a 个符号乘积的期望记为 $k_a$。按抽中负号数分类，或把负号位置选成均匀 r 元集，得着色变换中的内和除以 $\binom mr$ 正是 $k_{|S|}$。故 $H/B=\sum_{S\in I_n}k_{|S|}$。有 $k_0=1,\ k_1=c=1-2p$。给定前 a 个符号，剩余符号的和是 $mc$ 减去已抽符号和。乘以前 a 个符号的乘积再平均，每个已抽符号平方为 1，故
$$
(m-a)k_{a+1}=mc\,k_a-a\,k_{a-1}\qquad(1\le a<m).
$$
取 $b=1-3p\ge1/4$。当 $b\le k_a/k_{a-1}\le c$ 且 $k_{a-1}>0$ 时，下一比值至多 c，因为 $1/c\ge c$。下一比值至少 b 只须 $mp\ge a(1/b-b)$。而 $1/b-b=(6p-9p^2)/b\le24p$，所以 $a\le m/24$ 即可，含 $p=0$。所有充分大 n 上，归纳覆盖每个所需 a，得到 $b^a\le k_a\le c^a$。逐项相加即证。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → Finset ℕ := fun n => Finset.Icc 3 (6 * n + 2); let E : ℕ → Finset ℕ := fun n => (V n).filter (fun x => T x ≤ 6 * n + 2); let h : ℕ → Finset ℕ → ℕ := fun n s => ((E n).filter (fun x => ¬ (x ∈ s ↔ T x ∈ s))).card; let H : ℕ → ℕ → ℕ := fun n r => ((V n).powerset.filter (fun s => h n s = r)).card; let B : ℕ → ℕ → ℕ := fun n r => 2 ^ n * Nat.choose (5 * n) r; let I : ℕ → Finset (Finset ℕ) := fun n => (E n).powerset.filter (fun s => s.image T = s); let Z : ℕ → ℝ → ℝ := fun n z => ∑ s ∈ I n, z ^ s.card; let p : ℕ → ℕ → ℝ := fun n r => (r : ℝ) / (5 * (n : ℝ)); ∃ N : ℕ, 0 < N ∧ ∀ n r : ℕ, N ≤ n → 4 * r ≤ 5 * n → Z n (1 - 3 * p n r) ≤ (H n r : ℝ) / (B n r : ℝ) ∧ (H n r : ℝ) / (B n r : ℝ) ≤ Z n (1 - 2 * p n r))
~~~

</details>

## trace-integer-threshold

**次线性异色边的精确整数门槛**　等价定理　[L-collatz-trace-integer-threshold](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-trace-integer-threshold)

快捷步 T 将偶数减半，奇数 x 送到 (3x+1)/2。取 V={3,…,6n+2}，E={x∈V | T(x)≤6n+2}。给 V 任意二元着色，2 固定为白色。H(n,r) 数恰有 r 个 x∈E 与 T(x) 不同色的着色。令 Iⱼ 是用 j 代替 n 后满足 S⊆E 且 T(S)=S 的全部集合，含空集。对每个自然数序列 uₙ 且 uₙ/n→0、每个自然数 C，证明所有 j≥0 都有 |Iⱼ|≤C，当且仅当在任意大整数 n 有 H(n,uₙ)≤C·2ⁿ·二项式系数 C(5n,uₙ)。

<details><summary>English statement and starting points</summary>

Let T halve even inputs and send odd x to (3x+1)/2. Put V={3,…,6n+2} and E={x∈V | T(x)≤6n+2}. Color V with two colors and fix 2 as white. Let H(n,r) count colorings for which exactly r inputs x in E differ in color from T(x). For j≥0 define Eⱼ={x∈{3,…,6j+2} | T(x)≤6j+2} and let Iⱼ be the collection of all S⊆Eⱼ with T(S)=S, including the empty set. For every sequence of nonnegative integers uₙ with uₙ/n→0 and every integer C≥0, prove that |Iⱼ|≤C for all j≥0 if and only if arbitrarily large integers n satisfy H(n,uₙ)≤C·2ⁿ·binom(5n,uₙ).

Use the paper comparison with the invariant subset generating function. First freeze j and prove that every member survives all larger cutoffs. Proving both directions connects the square-root layer to F₃ since each invariant set is a union of complete cycles. To refute the equivalence, give one sequence and one constant with different truth values on the two sides. Deviations on finitely many tables do not decide the quantifier over arbitrarily large sizes.

</details>

**如何着手**　已有纸笔比较把归一化计数夹在不变子集生成式的两次取值之间。先固定 j，证明 Iⱼ 的每个成员在所有更大截断仍可用，再让 n 增大。交付双向证明能把平方根失配层的常数界接到 F₃，因为每个不变集恰为若干完整本原圈的并。若想推翻等价，要给同一个序列、同一常数在两侧得到相反结论。有限张表的误差不决定无界次出现的断言。

**纸面推导**

由 $u_n/n\to0$，终有 $4u_n\le m$，分母为正。若全体 $|I_j|\le C$，在夹逼式右端用 $0\le 1-2p\le1$，得 $H/B\le Z_n(1)=|I_n|\le C$。反向固定任意 j。对 $n\ge j$ 有 $I_j\subseteq I_n$，故在所有充分大的合格 n 上，
$$
Z_j(1-3p)\le Z_n(1-3p)\le H/B\le C .
$$
取无界合格子列，$p\to0$，有限和连续，故 $|I_j|\le C$。每个不变子集上的 T 是置换，分解成互不相交的本原圈。反过来任取完整位于 V 内的若干圈都给出这样的集合，所以 $|I_j|=2^{c_j}$。非平凡圈避开 1 和 2，每只都在有限截断内，任意有限批也在某个共同截断内。故存在某个有限 C 等价于 F₃。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → Finset ℕ := fun n => Finset.Icc 3 (6 * n + 2); let E : ℕ → Finset ℕ := fun n => (V n).filter (fun x => T x ≤ 6 * n + 2); let h : ℕ → Finset ℕ → ℕ := fun n s => ((E n).filter (fun x => ¬ (x ∈ s ↔ T x ∈ s))).card; let H : ℕ → ℕ → ℕ := fun n r => ((V n).powerset.filter (fun s => h n s = r)).card; let B : ℕ → ℕ → ℕ := fun n r => 2 ^ n * Nat.choose (5 * n) r; let I : ℕ → Finset (Finset ℕ) := fun n => (E n).powerset.filter (fun s => s.image T = s); ∀ u : ℕ → ℕ, Filter.Tendsto (fun n : ℕ => (u n : ℝ) / (n : ℝ)) Filter.atTop (nhds (0 : ℝ)) → ∀ C : ℕ, ((∀ j : ℕ, (I j).card ≤ C) ↔ (∀ L : ℕ, ∃ n : ℕ, L ≤ n ∧ H n (u n) ≤ C * B n (u n))))
~~~

</details>

## trace-pair-sampling

**任意最小间隔的日期差回返检验**　等价定理　[L-collatz-trace-pair-sampling](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-trace-pair-sampling)

快捷步 T 将偶数减半，奇数 x 送到 (3x+1)/2。取 V={3,…,6n+2}，E={x∈V | T(x)≤6n+2}。对任意自然数函数 g 和正整数 k，证明下述等价。存在某个规模，满足 T(S)=S 的 S⊆E 至少有 2ᵏ 个。另一侧要求所有充分大的 n 上，对每张满足 s(i+1)&gt;s(i)+g(i) 的非负整数日期表，数出 0≤i&lt;j&lt;n、3≤x≤n 且 T 的 s(j)−s(i) 次迭代将 x 送回自身的三元组。三元组数的 4 倍须至少为 (2k−1)n²，途中不限高度。

<details><summary>English statement and starting points</summary>

Let T halve even inputs and send odd x to (3x+1)/2. Put V={3,…,6n+2} and E={x∈V | T(x)≤6n+2}. For any g from nonnegative integers to nonnegative integers and any integer k≥1, prove this equivalence. At some size there are at least 2ᵏ subsets S⊆E with T(S)=S. On the other side, for all sufficiently large n and all nonnegative integer schedules with s(i+1)&gt;s(i)+g(i), four times the number of triples 0≤i&lt;j&lt;n, 3≤x≤n with T iterated s(j)−s(i) times returning x to itself is at least (2k−1)n². Intermediate heights are unrestricted.

Use least return lengths. For a cycle of length d, group the n dates modulo d and apply Cauchy to the sum of squared class sizes. With few cycles seek one schedule congruent to consecutive dates for every relevant length, respecting all gaps. A proof must handle excursions above the height cutoff and a threshold uniform in the schedule. A counterexample needs opposite truth values. Missing multiples among the dates alone leaves the difference test intact.

</details>

**如何着手**　按最小回返长度分组是已知起点。对一只长度为 d 的圈，把 n 个日期放入模 d 的各类，先对类大小的平方和用柯西不等式。反向若只有少数圈，可让整张日期表沿这些周期同时与连续日期同余，又满足给定间隔。完整交付须处理越出高度上限后返回的点，并证明门槛对所有日期表一致。反例需使两侧真值不同，只漏掉个别日期的倍数无法否定日期差判据。

**纸面推导**

左侧恰指至少 k 只非平凡圈。固定其中 k 只，取 n 至少为其全部最高点和长度总和的两倍。对长度 d 的一只，若模 d 的各类人数为 $a_b$，其贡献为
$$
d\sum_b\binom{a_b}2\ge(n^2-dn)/2.
$$
因为每对同余日期对应全部 d 个起点，反之最短周期整除任何回返日期差。相加即得目标。

若共有 $c<k$ 只，取其长度公倍数 L，空族取 1。递归选 $s(0)=0$，每个后项 $s(i+1)\equiv i+1\pmod L$ 且满足指定严格间隔。即使放开起点上限，单圈的贡献也仅为 $d\sum_{h=1}^{\lfloor(n-1)/d\rfloor}(n-hd)\le n^2/2$，用递减函数 $(n-x)_+$ 的右端矩形求和即得。原计数至多 $cn^2/2$，对每个正 n 都不够。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → Finset ℕ := fun n => Finset.Icc 3 (6 * n + 2); let E : ℕ → Finset ℕ := fun n => (V n).filter (fun x => T x ≤ 6 * n + 2); let I : ℕ → Finset (Finset ℕ) := fun n => (E n).powerset.filter (fun s => s.image T = s); let Q : ℕ → ℕ → ℕ := fun n t => ((Finset.Icc 3 n).filter (fun x => T^[t] x = x)).card; let R : ℕ → (ℕ → ℕ) → ℕ := fun n s => ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, Q n (s j - s i); ∀ (g : ℕ → ℕ) (k : ℕ), 0 < k → ((∃ a : ℕ, 2 ^ k ≤ (I a).card) ↔ (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ s : ℕ → ℕ, (∀ i : ℕ, s i + g i < s (i + 1)) → (2 * k - 1) * n ^ 2 ≤ 4 * R n s)))
~~~

</details>
