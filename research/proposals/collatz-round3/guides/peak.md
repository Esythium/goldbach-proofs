# 从两个最低点到开弧的峰高问题

[全辑索引](../README.md) · [真弧峰高的补充命题](peak_plus.md)

本页列出数学题面和研究提示。折叠的 Lean 部分是需要证明的命题类型。条件定理只证明显式前提下的结论。

- [以两个最低点截取可检验的长弧](#peak-two-lows)　数学推导
- [一条开弧的峰高估计推出全体正周期点有界](#peak-guard-bridge)　条件定理
- [固定奇输入数的无界双端低弧](#peak-guard-model)　数学推导
- [双端低弧筛选的最小分母证书](#peak-farey-cut)　等价定理

把整圈按最低的两个奇点切开。两条真弧都不用预先给定回程。能在开弧上得到的结果，比只在完整周期上使用的结论用途更广。

## 统一记号

在正整数上，快捷映射 $T$ 将偶数减半，将奇数 $x$ 送至 $(3x+1)/2$。真弧为 $x_i=T^i(x_0)$，$0\le i\le t$。长度 $t$ 按快捷步数计，$L$ 数 $[0,t)$ 上的奇输入，$P=\max_{0\le i\le t}x_i$ 包括两端和偶点。全圈另用 $A,K,M$ 表示最小正周期、奇输入总数和全状态最高点。$\lg=\log_2$，$\ln$ 为自然对数，$\alpha=\lg3,\ \gamma=\alpha-1$，$\Delta=A-\alpha K$。

- 对开弧令 $m=\min(x_0,x_t),\ n=\max(x_0,x_t)$。称弧满足 $G$，若 $t\ge1$，两端不同、为大于 1 且不被 3 整除的奇数，$2n\le3m+1$，并且每个 $0<i<t$ 都有 $x_i>n$。两种方向都允许。一个快捷步的弧内部为空。
- 对自然数 $a,b$ 定义 $R(m,a,b)$ 为 $b>0,\ 3^b<2^a,\ 2^am^b\le(3m+1)^b$。记 $\beta(m)$ 为可能的最小分母 $b$。入选弧指满足 $G$ 且 $\beta(m)\le2L$ 的真弧。$a,b$ 可另选，无须等于 $t,L$，也无须互素。该检验不要求存在回程。
- 谈全圈时 $m$ 取整圈最低点。涉及平方谷极限时，$K\to\infty$ 和 $m=K^{2+o(1)}$ 都是显式前提，峰指数按 $\lg M/K$ 计，归一化漂移按 $\mu=m\Delta/K$ 计。二者都与局部峰值 $P$ 和局部分母 $\beta(m)$ 有别。

## 与整圈结果的关系

peak-small-power 控制 $M^{19}\le cK^{20}$ 的本原圈。开弧上没有周期性或全圈迭代单射性，需要把边界亏损单列。peak-height 与 scale-height 涉及整圈最终统一多项式界，任意固定幂逐个排除另有 peak-fixed-power。这里改用一条弧、一个固定指数和一个统一常数，不能由这些整圈陈述直接获得。shell-square 的峰值是连续奇点的最大值，且依赖指定逆窗得分假设。ridge-square 在平方谷和指数峰条件下控制同一个峰的两翼，不能直接当作全部开弧上的估计。

以下为数学论证和问题核查。有限检验只作样本证据。未声称完成形式化或同行评审。

### 辅助计数界（peak-defect）

正整数上，T 把偶数减半，把奇数 x 送到 (3x+1)/2。取任意有限正整数集 S，在 S 上给每点赋予区间 [0,1] 内的实权重 f。每个 y∈S 的亏损是 f(y) 减去 S 中所有满足 T(x)=y 的 x 的权重之和后与 0 取较大者。令 D 为这些亏损之和。证明存在统一的实数 r>1 和 C>0，满足 r²⁰<2¹⁹，且对每个整数 t≥0，S 中不超过 2ᵗ 的点的权重之和至多 Crᵗ+t(t+1)D/2。S 中的点无需周期性。

令 $\mu(E)=\sum_{x\in S\cap E} f(x)$，$E$ 为任意正整数子集。有限测度的总量在取整个空间的原像时不变，故
$$
\mu(T^{-1}E)-\mu(E)=\mu(E^c)-\mu(T^{-1}E^c)\le D.
$$
最后一步先对 $S\cap E^c$ 的每个靶点聚合所有入边并取正部。$E^c\setminus S$ 的入边只产生非正项。迭代得 $\mu(T^{-t}E)\le\mu(E)+tD$。

写 $w_t(x)$ 为前 $t$ 步的奇输入数。令 $z=12/7$。$1\le x\le 2^{t-1}$ 时，配对的 $x$ 和 $x+2^{t-1}$ 在前 $t-1$ 个输入上奇偶相同。在第 $i$ 次迭代后，两值之差为 $2^{t-1-i}3^{w_i(x)}$，适用至 $i=t-1$，故最后一个输入奇偶相反。逐对归纳得
$\sum_{1\le x\le 2^t}z^{w_t(x)}=(1+z)^t$，零步基值为 1。因 $3^{147}<2^{233}$，若 $2^t<4\cdot3^{w_t(x)}$，则 $3^{w_t(x)+2}>2^t\ge 3^{147t/233}$。这样的起点至多 $z^2 r^t\le4r^t$ 个，其中 $r=(1+z)z^{-147/233}$。整数比较
$$
7^{86}12^{147}<19^{233},\qquad
19^{4660}<2^{4427}(7^{86}12^{147})^{20}
$$
给出 $r>1$ 和 $r^{20}<2^{19}$。

令 $N_t=\mu([1,2^t])$。逐步乘 2 展开得 $2^t T^t x\le3^{w_t(x)}(x+2^t-1)$，因为第 $i$ 步若有加项，至多贡献 $2^i3^{w_t(x)}$。对 $t\ge1$，区间里除上述例外外都有 $T^t x\le 2^{t-1}$。每个例外权重至多 1，所以
$N_t\le N_{t-1}+tD+4r^t$。从 $N_0\le1$ 求和即可取 $C=1+4r/(r-1)$。

[线性亏损估计](peak_plus.md#peak-linear-loss) 把这里的二次项降到线性阶，并给出阶数不可改善的例子。

## peak-two-lows

**以两个最低点截取可检验的长弧**　数学推导　[L-collatz-peak-two-lows](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-peak-two-lows)

正整数上，T 把偶数减半，把奇数 x 送到 (3x+1)/2。设从 m&gt;1 出发，A&gt;0 步后回到 m，内部各点严格大于 m。令 K 数这 A 步的奇输入，返回终点不计。证明在 1 至 A−1 时刻中有唯一最低点 n。它与 m 都是大于 1 且不被 3 整除的奇数，满足 2n≤3m+1。沿给定轨道的 m 到 n 与 n 到 m 两弧内部各点都严格大于 n。还有 3ᴷ&lt;2ᴬ 且 2ᴬmᴷ≤(3m+1)ᴷ，至少一条弧上的奇输入数 L 满足 L&lt;K≤2L。每弧计起点而不计终点。

<details><summary>English statement and starting points</summary>

On positive integers T halves even inputs and sends odd x to (3x+1)/2. Starting at m&gt;1, suppose that after A&gt;0 steps we are back at m and all intermediate values exceed m. Let K count odd inputs in these A steps, excluding the repeated endpoint. Prove there is a unique minimum n among times 1 through A−1. Both m and n are odd, exceed 1, and are indivisible by 3, with 2n≤3m+1. The two arcs from m to n and from n to m have all interior values above n. Also 3ᴷ&lt;2ᴬ and 2ᴬmᴷ≤(3m+1)ᴷ. At least one arc has an odd input count L satisfying L&lt;K≤2L, counting the initial but not the final value of each arc.

Minimal return and the product around a cycle control repetitions and total time. First compare the successor of the least point with a lower bound on every even point to settle the parity of the second least point among all states. Split there and use that same point throughout. Either orientation can hold the larger odd count. Choosing an arbitrary convenient odd endpoint could miss a hypothetical cycle. The result permits a rational test with denominator at most 2L using only endpoints and an odd count when cycle parameters are unavailable. A segment passing the test need not close up.

</details>

**如何着手**　最小返回和全圈乘积分别控制重复与总时长。先比较最低点的后继和任意偶点的下界，判定全状态次低点的奇偶，再在这个点分割。需要用同一个次低点完成所有结论，保留两种可能的长弧方向。仅给出一个容易检查的奇终点仍可能漏掉假想圈。所得结论允许在未知整圈参数时，只凭两端和弧内的奇输入数去测试一个分母不超过 2L 的有理数条件。通过此测试的开弧未必能接回成圈。

**纸面推导**

写 $x_0=m$。若 $x_i=x_j$ 且 $0\le i<j<A$，再迭代 $A-j$ 步得 $x_{A-(j-i)}=m$，违反内部严格大于 $m$。所以周期内各点互异。$m$ 为奇数，否则下一步更小。由 $m>1$ 得
$$
m<Tm=(3m+1)/2<2m.
$$
因此 $A>1$，次低点 $n=x_j$ 存在且 $n\le Tm$。圈内任意偶点在减半后仍不小于 $m$，故其值至少 $2m$，这就证明 $n$ 为奇数。奇步的输出不被 3 整除，之后每一步都保持这一性质。由 $m$ 出发走满一圈可知所有点都不被 3 整除。其余点都高于 $n$，于是两条弧均满足 $G$。

沿圈把每步的 $2x_{i+1}/x_i$ 相乘，偶步因子为 1，奇步为 $3+1/x_i$。因 $K\ge1$，得到
$3^K<2^A\le(3+1/m)^K$，即 $R(m,A,K)$。每条弧的起点为奇，故两段奇输入数都是正数，且之和为 $K$。取其中较大者即有 $L<K\le2L$。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun i x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) i; let W : ℕ → ℕ → ℕ := fun t x => ((Finset.range t).filter (fun i => X i x % 2 = 1)).card; let G : ℕ → ℕ → Prop := fun t x => 0 < t ∧ 1 < x ∧ 1 < X t x ∧ x ≠ X t x ∧ x % 2 = 1 ∧ X t x % 2 = 1 ∧ x % 3 ≠ 0 ∧ X t x % 3 ≠ 0 ∧ 2 * max x (X t x) ≤ 3 * min x (X t x) + 1 ∧ (∀ i : ℕ, 0 < i → i < t → max x (X t x) < X i x); let R : ℕ → ℕ → ℕ → Prop := fun m a b => 0 < b ∧ 3 ^ b < 2 ^ a ∧ 2 ^ a * m ^ b ≤ (3 * m + 1) ^ b; ∀ m A : ℕ, 1 < m → 0 < A → X A m = m → (∀ i : ℕ, 0 < i → i < A → m < X i m) → ∃ j : ℕ, 0 < j ∧ j < A ∧ (∀ i : ℕ, 0 < i → i < A → i ≠ j → X j m < X i m) ∧ G j m ∧ G (A - j) (X j m) ∧ R m A (W A m) ∧ ((W j m < W A m ∧ W A m ≤ 2 * W j m) ∨ (W (A - j) (X j m) < W A m ∧ W A m ≤ 2 * W (A - j) (X j m))))
~~~

</details>

## peak-guard-bridge

**一条开弧的峰高估计推出全体正周期点有界**　条件定理　[L-collatz-peak-guard-bridge](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-peak-guard-bridge)

正整数上，T 把偶数减半，把奇数 x 送到 (3x+1)/2。考察任意 t≥1 步真轨道段，两端为不同的奇数，均大于 1 且不被 3 整除。记较小端 m、较大端 n，要求 2n≤3m+1 且内部各点均大于 n。记 L 为前 t 个输入中奇数的个数，P 为含两端及偶点的全段最大值。仅取存在自然数 a,b 满足 1≤b≤2L、3ᵇ&lt;2ᵃ、2ᵃmᵇ≤(3m+1)ᵇ 的段。假设存在一个正整数 c 使所有入选段满足 P¹⁹≤cL²⁰。证明存在自然数 B 使所有入选段同时满足 t≤B 和 P≤B，且存在自然数 N 使任一有正返回时间的正整数均不超过 N。

<details><summary>English statement and starting points</summary>

On positive integers T halves even inputs and sends odd x to (3x+1)/2. Consider any actual trajectory segment of t≥1 steps with distinct odd endpoints both greater than 1 and indivisible by 3. Write m and n for the smaller and larger endpoint. Require 2n≤3m+1 and every interior value to exceed n. Let L count odd inputs in the t steps and P be the maximum over all values including both endpoints and even values. Retain only segments admitting nonnegative integers a,b with 1≤b≤2L, 3ᵇ&lt;2ᵃ and 2ᵃmᵇ≤(3m+1)ᵇ. Assume there is a positive integer c with P¹⁹≤cL²⁰ on every retained segment. Prove there is a natural number B bounding both t and P on every retained segment and a natural number N bounding every positive integer having any positive return time.

There is a small power exclusion argument for entire cycles. First check whether the endpoint and interior conditions rule out repetitions on a segment. Give all its states unit weight and compute the total incoming deficit. Supply both a counting estimate valid for open segments and a reduction from arbitrary periodic points to eligible segments. Restricting the estimate to periodic points would leave the first conclusion unresolved. The height hypothesis remains to be proved. Boundedness of positive periodic points would still allow other finite cycles or escaping trajectories.

</details>

**如何着手**　小幂峰高排除法已有整圈版本。先验证两端和内点条件能否排除开段内的重复，再为该段的全体状态赋单位权重，计算总入边亏损。应交付可用于开段的计数估计和从任意周期点到一条合格弧的推导，不能直接把开段当成周期点集。若只能控制闭段，就未覆盖题目的首个结论。这是一条条件归约，峰高假设尚待证明。推出正周期点有界也仍允许其他有限圈或无界逃逸轨道。

**纸面推导**

先看一条入选弧 $x_0,\ldots,x_t$。若 $x_i=x_j$，$0\le i<j\le t$，再走 $t-j$ 步就有 $x_{t-(j-i)}=x_t$。这个更早的点既不能是起点，也不能是内部点，故各点互异。令 $S$ 为这 $t+1$ 个点，每点权重 1。除起点外各点至少有一个来自 $S$ 的前驱，故亏损至多 1。

取最小非负整数 $h$ 使 $P\le2^h$，则 $2^h<2P$。由辅助计数界得
$$
L\le t+1\le Cr^h+h(h+1)/2\le C' r^h.
$$
其中 $C'$ 可统一选取，因为 $r>1$ 时二次多项式除以 $r^h$ 趋于零。结合前提得到
$$
1<2^{19}c(C')^{20}(r^{20}/2^{19})^h.
$$
括号小于 1，故 $h$ 有统一上界，$P$ 也有界。各点互异且为不超过 $P$ 的正整数，故 $t+1\le P$。

再取任意正周期点 $u$ 与其最小正周期 $A$，按最低点旋转一周，奇输入总数 $K$ 不变。最低点为 1 时只有 $1,2$。其余情形由 peak-two-lows 可取入选弧，$K\le2L\le2B$。整圈乘积给出 $2^A\le4^K$ 且 $2^A>3^K$。对从 $u$ 出发的全圈按辅助计数界中的逐步展开有
$$
u\le(2^A-3^K)u\le 3^K(2^A-1)\le12^K.
$$
所以 $\max(2,12^{2B})$ 即可。全程没有预设开弧闭合，也没有证明前提。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun i x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) i; let W : ℕ → ℕ → ℕ := fun t x => ((Finset.range t).filter (fun i => X i x % 2 = 1)).card; let P : ℕ → ℕ → ℕ := fun t x => (Finset.range (t + 1)).sup (fun i => X i x); let G : ℕ → ℕ → Prop := fun t x => 0 < t ∧ 1 < x ∧ 1 < X t x ∧ x ≠ X t x ∧ x % 2 = 1 ∧ X t x % 2 = 1 ∧ x % 3 ≠ 0 ∧ X t x % 3 ≠ 0 ∧ 2 * max x (X t x) ≤ 3 * min x (X t x) + 1 ∧ (∀ i : ℕ, 0 < i → i < t → max x (X t x) < X i x); let R : ℕ → ℕ → ℕ → Prop := fun m a b => 0 < b ∧ 3 ^ b < 2 ^ a ∧ 2 ^ a * m ^ b ≤ (3 * m + 1) ^ b; let D : ℕ → ℕ → Prop := fun t x => G t x ∧ (∃ a b : ℕ, R (min x (X t x)) a b ∧ b ≤ 2 * W t x); (∃ c : ℕ, 0 < c ∧ ∀ x t : ℕ, D t x → (P t x) ^ 19 ≤ c * (W t x) ^ 20) → ((∃ B : ℕ, ∀ x t : ℕ, D t x → t ≤ B ∧ P t x ≤ B) ∧ (∃ N : ℕ, ∀ x k : ℕ, 0 < x → 0 < k → X k x = x → x ≤ N)))
~~~

</details>

## peak-guard-model

**固定奇输入数的无界双端低弧**　数学推导　[L-collatz-peak-guard-model](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-peak-guard-model)

正整数上，T 把偶数减半，把奇数 x 送到 (3x+1)/2。证明对每个正整数 d 和每个自然数 B 都存在 t&gt;d 和一段 t 步真轨道。两端是不同的奇数，均大于 1 且不被 3 整除，较小端 m&gt;B，较大端 n 满足 2n≤3m+1，所有内部点都高于 n。前 d 个输入全奇，此后至第 t 个输入全偶，奇输入共 d 个，终点不计。同时不存在自然数 a,b 满足 1≤b≤2d、3ᵇ&lt;2ᵃ 和 2ᵃmᵇ≤(3m+1)ᵇ。

<details><summary>English statement and starting points</summary>

On positive integers T halves even inputs and sends odd x to (3x+1)/2. Prove that for every positive integer d and natural number B some actual trajectory segment of t&gt;d steps has the following properties. Its endpoints are distinct odd integers greater than 1 and indivisible by 3. The smaller endpoint m exceeds B, the larger endpoint n satisfies 2n≤3m+1 and every interior value exceeds n. The first d inputs are odd and all remaining inputs through step t are even. There are exactly d odd inputs, excluding the terminal value. No nonnegative integers a,b satisfy 1≤b≤2d, 3ᵇ&lt;2ᵃ and 2ᵃmᵇ≤(3m+1)ᵇ.

Adding 1 to the state turns consecutive odd steps into geometric growth. Start by choosing the total time so that the ratio of the dth power of 3 to the corresponding power of 2 lies in a suitable range for comparing endpoints. Then impose a congruence giving the exact final run of even steps. For each fixed d the lower endpoint must grow arbitrarily large while all the indicated denominators are excluded. A symbolic word or a few examples of d would be insufficient. This identifies an obstruction to using the endpoint geometry alone. It leaves the uniform peak conjecture with the rational test in place open.

</details>

**如何着手**　连续奇步可通过给状态加 1 来化成几何增长。先选一个总步数，使 3 的 d 次幂与相应 2 的幂之比落在适合比较两个端点的范围，再用一个同余保证末尾偶步数恰好合适。须对每个固定 d 都能把较低端任意推高，同时排除全部指定分母。只给一串奇偶符号或只验证几个 d 无法达到要求。结论指出用端点和内部高低关系单独控制峰值的障碍，并未否定保留有理数检验后的统一峰高猜想。

**纸面推导**

固定 $d\ge1$。取最小整数 $a\ge0$ 使 $2\cdot3^d<3\cdot2^a$。因 $(3/2)^d\ge3/2$，有 $a>d$。写 $q=a-d\ge1$，则
$$
3/4\le u=3^d/2^a<3/2,\quad u\ne1.
$$
由 $3^d$ 在模 $2^{q+1}$ 下可逆及中国剩余定理，可取任意大的整数 $k$ 满足
$3\mid k,\quad 3^d k\equiv1+2^q\pmod{2^{q+1}}$。
这样的 $k$ 必为奇数。取 $x=2^d k-1$，前 $d$ 步有 $x_i=3^i2^{d-i}k-1$，$0\le i\le d$，其中前 $d$ 个输入全奇。$x_d$ 恰被 $2^q$ 整除，接下来恰有 $q$ 个偶输入，终点 $y=(3^dk-1)/2^q$ 为奇。两端都不被 3 整除。

当 $k$ 沿该等差数列趋于无穷，$y/x\to u\in(2/3,3/2)\setminus\{1\}$，故两端最终相异并满足 $2n\le3m+1$。第一步后值与 $x$ 的比趋于 $3/2$，最后一步前值与 $x$ 的比趋于 $2u$，二者都严格大于 $\max(1,u)$。前升后降，故所有内点都严格高于两端。取 $k$ 大到 $m>\max(B,2d\,4^{2d})$。由幂差公式，对 $1\le b\le2d$，
$$
(3m+1)^b-(3m)^b\le b(3m+1)^{b-1}<m^b.
$$
若 $3^b<2^v$，必有 $2^v\ge3^b+1$，不可能同时满足右端不等式。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun i x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) i; let W : ℕ → ℕ → ℕ := fun t x => ((Finset.range t).filter (fun i => X i x % 2 = 1)).card; let G : ℕ → ℕ → Prop := fun t x => 0 < t ∧ 1 < x ∧ 1 < X t x ∧ x ≠ X t x ∧ x % 2 = 1 ∧ X t x % 2 = 1 ∧ x % 3 ≠ 0 ∧ X t x % 3 ≠ 0 ∧ 2 * max x (X t x) ≤ 3 * min x (X t x) + 1 ∧ (∀ i : ℕ, 0 < i → i < t → max x (X t x) < X i x); let R : ℕ → ℕ → ℕ → Prop := fun m a b => 0 < b ∧ 3 ^ b < 2 ^ a ∧ 2 ^ a * m ^ b ≤ (3 * m + 1) ^ b; ∀ d B : ℕ, 0 < d → ∃ x t : ℕ, G t x ∧ B < min x (X t x) ∧ d < t ∧ W t x = d ∧ (∀ i : ℕ, i < d → X i x % 2 = 1) ∧ (∀ i : ℕ, d ≤ i → i < t → X i x % 2 = 0) ∧ (∀ a b : ℕ, b ≤ 2 * d → ¬ R (min x (X t x)) a b))
~~~

</details>

## peak-farey-cut

**双端低弧筛选的最小分母证书**　等价定理　[L-collatz-peak-farey-cut](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-peak-farey-cut)

给定整数 m≥2。称非负整数对 a,b 合格，若 b≥1、3ᵇ&lt;2ᵃ 且 2ᵃmᵇ≤(3m+1)ᵇ。证明总有合格对满足 b≤3m。再证明对任意合格对 a,b，b 是所有合格对中最小的分母，当且仅当存在非负整数 p,q,r,s 使 q 和 s 为正数，rq=ps+1，2ᵖ≤3ᑫ，(3m+1)ˢ&lt;2ʳmˢ，并有 a=p+r、b=q+s。合格条件本身不要求 a,b 互素。

<details><summary>English statement and starting points</summary>

Fix an integer m≥2. A pair of nonnegative integers a,b qualifies if b≥1, 3ᵇ&lt;2ᵃ and 2ᵃmᵇ≤(3m+1)ᵇ. Prove that some qualifying pair has b≤3m. For every qualifying pair a,b prove that b is the least denominator of any qualifying pair if and only if there are nonnegative integers p,q,r,s with q and s positive, rq=ps+1, 2ᵖ≤3ᑫ, (3m+1)ˢ&lt;2ʳmˢ, a=p+r and b=q+s. Qualification itself imposes no coprimality condition.

The power test selects rational numbers in an interval open on the left and closed on the right. Try denominator 3m and the first power of 2 exceeding the corresponding power of 3 to prove existence. Then construct neighbors of a reduced fraction with least denominator, checking the strict inequality on the right. Give both existence of the certificate and a proof that it rules out all smaller denominators. Scanning a few examples leaves the general case open. This permits exact integer tests of whether an odd input budget allows a qualifying denominator. It guarantees neither a return path nor a height bound.

</details>

**如何着手**　幂检验选取一个左开右闭的有理数区间。先尝试用分母 3m 和刚超过相应 3 的幂的最小 2 的幂证明有解。再从最小分母的既约分数出发构造左右邻项，核对右侧的严格不等式。应给出证书存在性以及由证书排除全部更小分母的证明，少数样例的逐项扫描缺少统一性。这样可以用纯整数运算判断一段轨道的奇输入数能否容纳允许的分母。这个检验不保证回程存在，也不给峰高上界。

**纸面推导**

固定 $m\ge2$，把幂不等式写作
$\log_2 3<a/b\le\log_2(3+1/m)$。取 $b=3m$，令 $a$ 为使 $2^a>3^b$ 的最小整数，则 $2^a\le2\cdot3^b$。由 $(1+1/(3m))^{3m}\ge2$ 即得存在性。

若 $b$ 最小，$a,b$ 必互素，否则约分降低分母。区间包含于 $(1,2)$，故 $b\ge2$。取 $1\le q<b$ 满足 $aq\equiv1\pmod b$，置
$$
p=(aq-1)/b,\qquad s=b-q,\qquad r=a-p.
$$
$p\ge0$ 且 $p<a$，$rq-ps=1$，故 $p/q<a/b<r/s$。两邻项分母严格更小，不能落在区间内，因而左邻项至多为左端，右邻项严格大于右端，给出所需的幂比较。

反过来，给定这样的证书。任意可行 $u/v$ 都有 $p/q<u/v<r/s$，因而 $uq-pv$ 和 $rv-us$ 为正整数。由
$v=(uq-pv)s+(rv-us)q\ge s+q=b$，即得最小性。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let R : ℕ → ℕ → ℕ → Prop := fun m a b => 0 < b ∧ 3 ^ b < 2 ^ a ∧ 2 ^ a * m ^ b ≤ (3 * m + 1) ^ b; ∀ m : ℕ, 2 ≤ m → ((∃ a b : ℕ, R m a b ∧ b ≤ 3 * m) ∧ (∀ a b : ℕ, (R m a b ∧ (∀ u v : ℕ, R m u v → b ≤ v)) ↔ (R m a b ∧ (∃ p q r s : ℕ, 0 < q ∧ 0 < s ∧ r * q = p * s + 1 ∧ 2 ^ p ≤ 3 ^ q ∧ (3 * m + 1) ^ s < 2 ^ r * m ^ s ∧ a = p + r ∧ b = q + s)))))
~~~

</details>
