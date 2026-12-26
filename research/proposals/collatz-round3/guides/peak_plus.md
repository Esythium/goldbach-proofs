# 真弧峰高的补充命题

[全辑索引](../README.md) · [从两个最低点到开弧的峰高问题](peak.md)

本页列出数学题面和研究提示。折叠的 Lean 部分是需要证明的命题类型。条件定理只证明显式前提下的结论。

- [回程的剩余奇数乘积检验](#peak-return-sieve)　数学推导
- [任意多段真爬升的有限漂移预算](#peak-rise-budget)　数学推导
- [小入口高峰两翼能否同时稀疏](#peak-sparse-wings)　开放问题 · 真值未定
- [无分母限制时的端点幂高问题](#peak-endpoint-power)　开放问题 · 真值未定
- [不同长度奇偶前缀的加权计数](#peak-variable-prefix)　数学推导
- [多个高段的偶步损失与段外高奇输入](#peak-excursion-sum)　数学推导
- [加权轨道计数的线性亏损及其必要性](#peak-linear-loss)　数学推导
- [跨同一切口的低端弧有对数节省](#peak-crossing-count)　数学推导

快捷映射 $T$ 在正整数上把偶数减半，把奇数 $x$ 送到 $(3x+1)/2$。真弧的状态为 $x_i=T^i(x_0)$，第 $i$ 步以 $x_i$ 为输入。统计长度为 $t$ 的弧的奇输入数 $L$ 时取 $0\le i<t$，峰值 $P$ 按 $0\le i\le t$ 的全部状态计。全圈按最小正周期 $A$ 计一周，$m,K,M$ 分别为最低点、奇输入数和全状态最高点。$\lg=\log_2$，$\ln$ 为自然对数，$\alpha=\lg3$，$\gamma=\alpha-1$，$\Delta=A-\alpha K$，$\mu=m\Delta/K$。

对满足 $G$ 的开弧，令 $m,n$ 为较小和较大端。$G$ 指两端不同、为大于 1 且不被 3 整除的奇数，$2n\le3m+1$，内部点全高于 $n$。对自然数 $a,b$，用 $R(m,a,b)$ 表示 $b\ge1,\ 3^b<2^a,\ 2^a m^b\le(3m+1)^b$。入选弧还要求存在这样的 $a,b$，满足 $b\le2L$。开弧未必能接成圈。

各题均单独陈述所需假设。关于特殊高度区的条件命题只能在给定前提下使用。开放问题均未定真伪，有限算例不替代统一证明。

## peak-return-sieve

**回程的剩余奇数乘积检验**　数学推导　[L-collatz-peak-return-sieve](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-peak-return-sieve)

正整数上 T 把偶数减半，把奇数 u 送到 (3u+1)/2。自 x 按最小正周期走一圈，走 t 步时到 y，0&lt;t&lt;周期。两端 x,y 为不同的奇数，均大于 1 且不被 3 整除。令 m,n 为较小和较大端，要求 2n≤3m+1，圈内其他点都高于 n。前 t 步有 L 个奇输入，至少占全圈一半。证明存在整数 1≤d≤L、d≤s≤2d，使 b=L+d、a=t+s 满足 3ᵇ&lt;2ᵃ、2ᵃmᵇ≤(3m+1)ᵇ，并有 3ᵈ−2ᵈ≤2ˢx−3ᵈy 和 2ˢx≤(3y+1)∏(3+1/z)。乘积取大于 n、不被 3 整除且未出现在 x 到 y 这段中的最小 d−1 个正奇数 z。空积为 1。

<details><summary>English statement and starting points</summary>

On positive integers T halves even inputs and sends odd u to (3u+1)/2. Start at x and take one least positive period. Reach y after t steps, strictly between the start and the return. The endpoints x,y are distinct odd integers above 1 and indivisible by 3. Write m,n for the smaller and larger. Assume 2n≤3m+1 and every other point in the cycle exceeds n. The first t steps have L odd inputs accounting for at least half the cycle total. Prove there exist integers 1≤d≤L and d≤s≤2d such that b=L+d and a=t+s satisfy 3ᵇ&lt;2ᵃ and 2ᵃmᵇ≤(3m+1)ᵇ, with 3ᵈ−2ᵈ≤2ˢx−3ᵈy and 2ˢx≤(3y+1)∏(3+1/z). Take the product over the smallest d−1 odd positive integers z above n, indivisible by 3 and absent from the segment from x to y. An empty product is 1.

Cutting at the two lowest points gives a rational test for the whole cycle but does not test the return itself. First isolate the initial odd input y in the return product and sort the remaining available odd numbers, excluding the interior of the observed segment. Bound the additive term from below using each odd step of the return. All inequalities need simultaneous witnesses. Different parameters for different tests do not suffice. This gives a necessary test even without the return path. The actual segment from 871 to 797 passes the rational test but fails the return product upper bound. Passing all the tests still cannot guarantee closure.

</details>

**如何着手**　两最低点截取给出全圈的有理数检验，但检验本身没有核对回程。先用首个奇输入 y 单独计算回程乘积，再按大小排列尚可用的奇数，注意不能重复使用去程内部点。同时从回程每个奇步的加项给出下界。须为同一对参数给出全部不等式，分别找到不同见证不够。这样可在未知回程时做必要性筛选。例如真弧 871 到 797 通过有理数检验，却过不了回程的乘积上界。通过全部筛选仍不保证闭合。

**纸面推导**

设 $A$ 为最小正周期。整圈除最后重复点外各点互异，若 $x_i=x_j$ 且 $0\le i<j<A$，继续 $A-j$ 步即得更短的正返回。由 $x$ 不被 3 整除，每次迭代后仍不被 3 整除。给回程取 $s=A-t$，$d$ 为其中奇输入数，故 $d\ge1$ 且 $d+L$ 等于整圈奇输入数。对整圈乘上各步 $2x_{i+1}/x_i$，每个偶步贡献 1，每个奇步贡献 $3+1/x_i$，故 $3^{L+d}<2^{t+s}\le(3+1/m)^{L+d}$。大于 $n$ 的 $6k+1$ 型整数在去掉去程有限个值后仍有无限多个，因此剩余奇数按升序有任意长的有限前缀。

由长弧假设和奇输入的定义， $1\le d\le L,\ s\ge d$。回程乘积给 $2^s x\le4^d y$，而 $y<2x$，故 $s\le2d$。整圈满足 $R(m,t+s,L+d)$。把回程奇输入时刻按顺序记作 $i_0,\ldots,i_{d-1}$。逐步展开得
$$
2^s x-3^d y=\sum_{j=0}^{d-1}2^{i_j}3^{d-1-j}
\ge\sum_{j=0}^{d-1}2^j3^{d-1-j}=3^d-2^d.
$$
回程除首个奇输入 $y$ 以外的奇输入互异，均在剩余集合内，排序后逐一不低于 $z_j$。乘积因子随输入递减，即得上界。

**实际检验。** 从 871 起取 35 个快捷步，到 797，奇输入 22 个。枚举 $1\le d\le22,\ d\le s\le2d$，以 $m=797$ 代入 $3^{22+d}<2^{35+s}$ 及 $2^{35+s}m^{22+d}\le(3m+1)^{22+d}$，只剩 $d=19,s=30$。即使放松为每个 $z_j\ge871$，仍有 $2^{30}\cdot871^{19}>(3\cdot797+1)(3\cdot871+1)^{18}$，故这一弧无法充当所述长弧。这项有限比较不排除其他长弧。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun i x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) i; let W : ℕ → ℕ → ℕ := fun t x => ((Finset.range t).filter (fun i => X i x % 2 = 1)).card; let G : ℕ → ℕ → Prop := fun t x => 0 < t ∧ 1 < x ∧ 1 < X t x ∧ x ≠ X t x ∧ x % 2 = 1 ∧ X t x % 2 = 1 ∧ x % 3 ≠ 0 ∧ X t x % 3 ≠ 0 ∧ 2 * max x (X t x) ≤ 3 * min x (X t x) + 1 ∧ (∀ i : ℕ, 0 < i → i < t → max x (X t x) < X i x); let R : ℕ → ℕ → ℕ → Prop := fun m a b => 0 < b ∧ 3 ^ b < 2 ^ a ∧ 2 ^ a * m ^ b ≤ (3 * m + 1) ^ b; ∀ x A t : ℕ, 0 < x → t < A → X A x = x → (∀ i : ℕ, 0 < i → i < A → X i x ≠ x) → G t x → (∀ i : ℕ, t < i → i < A → max x (X t x) < X i x) → W A x ≤ 2 * W t x → (let y := X t x; let good : ℕ → Prop := fun v => max x y < v ∧ v % 2 = 1 ∧ v % 3 ≠ 0 ∧ (∀ i : ℕ, i ≤ t → X i x ≠ v); ∃ (d s : ℕ) (z : ℕ → ℕ), 1 ≤ d ∧ d ≤ W t x ∧ d ≤ s ∧ s ≤ 2 * d ∧ R (min x y) (t + s) (W t x + d) ∧ 3 ^ d + 3 ^ d * y ≤ 2 ^ s * x + 2 ^ d ∧ (∀ i : ℕ, i < d - 1 → good (z i) ∧ (∀ v : ℕ, good v → v < z i → ∃ j : ℕ, j < i ∧ z j = v)) ∧ (∀ i j : ℕ, i < j → j < d - 1 → z i < z j) ∧ 2 ^ s * x * (∏ i ∈ Finset.range (d - 1), z i) ≤ (3 * y + 1) * (∏ i ∈ Finset.range (d - 1), (3 * z i + 1))))
~~~

</details>

## peak-rise-budget

**任意多段真爬升的有限漂移预算**　数学推导　[L-collatz-peak-rise-budget](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-peak-rise-budget)

设正整数轨道有 A 步，偶数减半，奇数 y 变为 (3y+1)/2。状态记为 x₀ 至 x\_A，均不低于正整数 m。令 K 为前 A 个输入中的奇数个数。任取有限个两两不交的半开整数区间 [u,v)，其中 0≤u&lt;v≤A。每段各选非负整数 ℓ，要求 2^ℓ(xᵥ+1)≥3^ℓ(xᵤ+1)。证明 3m ln(2ᴬx\_A/(3ᴷx₀))+∑(ℓ−3+3(2/3)^ℓ)≤K。这里 ln 是自然对数，求和按所有选中区间进行。区间数没有额外限制，不要求轨道闭合。

<details><summary>English statement and starting points</summary>

Take an A step trajectory on positive integers, halving even inputs and sending odd y to (3y+1)/2. Write its states as x₀ through x\_A, all at least a positive integer m. Let K count odd inputs in the first A steps. Select any finite family of disjoint half open integer intervals [u,v) with 0≤u&lt;v≤A. Give each its own nonnegative integer ℓ satisfying 2^ℓ(xᵥ+1)≥3^ℓ(xᵤ+1). Prove 3m ln(2ᴬx\_A/(3ᴷx₀))+∑(ℓ−3+3(2/3)^ℓ)≤K. The logarithm is natural and the sum runs over the selected intervals. No further limit on their number or return of the trajectory is required.

The logarithmic product splits the correction into contributions from odd inputs. Start by tracking the growth of the state plus 1 on each branch. Count backwards over the last ℓ odd inputs of an interval and estimate the ratio of m to each input. All disjoint intervals must fit one budget, including ℓ equal to zero and successive intervals sharing an endpoint. A single interval or an asymptotic estimate does not give the requested finite result. The inequality measures drift and repeated rises on one open trajectory. It gives no uniform bound on periodic points by itself.

</details>

**如何着手**　对数乘积把修正量分配给每个奇输入。可以先看状态加 1 之后每种分支能有多快的增长，再由段尾倒数最后 ℓ 个奇输入，逐个估计 m 与该输入的比。需在同一个预算中容纳全部不交区间，并核对 ℓ 为零和相邻区间共用端点的情形。只给单段或渐近估计无法得到多段有限结论。该式能在一条未闭合轨道上同时衡量漂移和多次爬升，未直接给出周期点的统一上界。

**纸面推导**

证明中用 $[s,t)$ 代表任一所选 $[u,v)$。奇步把状态加 1 后的量乘以 $3/2$，偶步不增。每个所选段有至少 $\ell$ 个奇输入。对末尾倒数第 $j$ 个奇输入 $x_i$，$1\le j\le\ell$，有
$$
\frac m{x_i}\le\frac{m+1}{x_i+1}\le (3/2)^{j-\ell}.
$$
因为 $x_t+1\le(3/2)^j(x_i+1)$ 且 $x_t+1\ge(3/2)^\ell(m+1)$。这些项的和至多 $3(1-(2/3)^\ell)$，其余奇输入按 1 计。各段不重叠，再用 $3m\ln(1+1/(3x_i))\le m/x_i$ 对全弧的奇输入求和，得到结论。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun i x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) i; let W : ℕ → ℕ → ℕ := fun t x => ((Finset.range t).filter (fun i => X i x % 2 = 1)).card; ∀ (x A m : ℕ) (S : Finset ℕ) (u v l : ℕ → ℕ), 0 < m → (∀ i : ℕ, i ≤ A → m ≤ X i x) → (∀ i ∈ S, u i < v i ∧ v i ≤ A ∧ 3 ^ (l i) * (X (u i) x + 1) ≤ 2 ^ (l i) * (X (v i) x + 1)) → (∀ i ∈ S, ∀ j ∈ S, i ≠ j → v i ≤ u j ∨ v j ≤ u i) → 3 * (m : ℝ) * Real.log (((2 : ℝ) ^ A * (X A x : ℝ)) / ((3 : ℝ) ^ (W A x) * (x : ℝ))) + (∑ i ∈ S, ((l i : ℝ) - 3 + 3 * ((2 : ℝ) / 3) ^ (l i))) ≤ (W A x : ℝ))
~~~

</details>

## peak-sparse-wings

**小入口高峰两翼能否同时稀疏**　开放问题 · 真值未定　[L-collatz-peak-sparse-wings](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-peak-sparse-wings)

开放问题，真值未知。正整数轨道每步将偶数减半，将奇数 y 送到 (3y+1)/2。对整数 N≥1 取 t≤2N 步轨道，各状态互异，两端不超过 N⁴，内部各点大于 N⁴。最高点 P 在时刻 0&lt;j&lt;t 且 P¹⁰≥2ᴺ。令 U 为时刻 0 至 j−1 的偶输入数，V 为时刻 j 至 t−1 的奇输入数，γ=log₂3−1。是否存在统一自然数 N₀，使所有 N&gt;N₀ 的这类轨道都满足 U+γV&gt;11N/100000？反例须在任意大的 N 上实现 U+γV≤11N/100000。

<details><summary>English statement and starting points</summary>

Open problem with unknown truth value. On positive integers halve even inputs and send odd y to (3y+1)/2. For integer N≥1, take a trajectory of t≤2N steps with all states distinct. Both endpoints are at most N⁴ and all interior values exceed N⁴. The maximum P occurs at time 0&lt;j&lt;t and satisfies P¹⁰≥2ᴺ. Count even inputs at times 0 through j−1 as U and odd inputs at times j through t−1 as V. Put γ=log₂3−1. Is there one natural number N₀ such that every such trajectory for N&gt;N₀ has U+γV&gt;11N/100000? Refutation requires examples with U+γV≤11N/100000 for arbitrarily large N.

The problem is open and its truth value is unknown. A run of odd steps consumes factors of 2 in the initial state plus 1. Splitting at even inputs before the peak gives logarithmic growth of U. The gap is a linear bound or a joint estimate with the odd inputs after the peak. Test both sides at one integer peak. Two separate symbolic words are insufficient. A positive answer with an additional high input estimate at the quadratic minimum scale would exclude a class of hypothetical cycles with normalized drift at least 0.239. Refutation needs actual segments satisfying all conditions with the joint count at most the threshold for arbitrarily large N. A single low count is insufficient and open segments need not close.

</details>

**如何着手**　本题开放，真值未知。连续奇步会耗尽入口加 1 的二进阶。先按峰前的偶步分块，可证 U 至少按对数级增长，尚缺线性下界或与峰后奇步的联合估计。可从同一整数峰顶向两侧检验，不能分别给两串形式字。正面若结合平方谷的高日估计，可排除归一化漂移至少 0.239 的一类假想圈。负面须构造任意大参数下符合全部条件且联合计数不超过阈值的真段，单个低计数例子不够。开放段反例不保证形成圈。

**已知切入点与缺口**

开放，真值未知。若要否定，须给出无界 $N$ 和符合全部条件且 $U+\gamma V\le11N/100000$ 的真弧。一个分块估计已排除固定 $U$ 的做法。连续 $d$ 个奇输入从 $y$ 出发会把 $y+1$ 乘 $(3/2)^d$，故 $2^d\mid y+1$。于是加 1 后的二进对数在该块中至多乘 $\alpha=1+\gamma$。每个偶步使该对数减少。峰前至多 $U+1$ 个奇块，所以
$$
N/10<\lg(P+1)\le\alpha^{U+1}\lg(N^4+1).
$$
因此 $U$ 至少有对数阶的下界。若 $U$ 随 $N$ 增长，该论证不能排除 $U+\gamma V$ 低于给定的线性门槛。未得到统一排除，也未找到无穷反例族。

**参数如何出现。** 纯作条件应用。取假想本原圈序列 $K\to\infty,\ m=K^{2+o(1)},\ M^{10}\ge2^K$，并假定 $\mu=m\Delta/K\ge0.239$ 及以下高日估计
$$
3m(\ln2)\Delta\le C_*(K-H)+o(K),\quad
C_*=\frac{3\alpha}{4}\frac{1.43425-3/8}{2.10},
$$
其中 $H$ 数高于 $K^4$ 的奇输入。**这里没有证明高日估计，也不把它用于其他尺度。** 取 $N=K$。从最低点看，围住最高点的连续高段和紧邻它的低端点给出题设弧。两端不会是同一时刻绕圈重合，因为最低点及其后继都不超过 $K^4$，而整圈长度由 $2^A\le4^K$ 得 $A\le2K$。若峰前有 $J$ 个奇输入，$J+V\le H+1$ 且 $\lg M\le4\lg K+\gamma J-U+\Delta$。最后一式来自对数逐步相加，整圈的正修正和恰为 $\Delta$。代入前提并用 $\Delta=O(K/m)$ 得
$$
(U+\gamma V)/K\le\gamma(1-3(\ln2)\mu/C_*)-0.1+o(1).
$$
$\gamma<0.584963,\ C_*/(3\ln2)<0.288346$，可用 $\ln a=2\sum_{j\ge0}((a-1)/(a+1))^{2j+1}/(2j+1)$ 在 $a=2,3$ 各截取前 25 项加几何尾界核实。右侧常数部分至多 $0.584963(1-0.239/0.288346)-0.1<0.000108$。这解释了给定门槛和正面答案的条件作用。无界开弧反例并不表示存在无界圈。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun i x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) i; let P : ℕ → ℕ → ℕ := fun t x => (Finset.range (t + 1)).sup (fun i => X i x); let lg : ℝ → ℝ := fun z => Real.log z / Real.log 2; let g : ℝ := lg 3 - 1; ∃ N₀ : ℕ, ∀ N x t j : ℕ, N₀ < N → 0 < x → t ≤ 2 * N → 0 < j → j < t → x ≤ N ^ 4 → X t x ≤ N ^ 4 → (∀ i : ℕ, 0 < i → i < t → N ^ 4 < X i x) → (∀ i k : ℕ, i < k → k ≤ t → X i x ≠ X k x) → X j x = P t x → 2 ^ N ≤ (P t x) ^ 10 → (let U := ((Finset.range j).filter (fun i => X i x % 2 = 0)).card; let V := ((Finset.Ico j t).filter (fun i => X i x % 2 = 1)).card; 11 * (N : ℝ) / 100000 < (U : ℝ) + g * (V : ℝ)))
~~~

</details>

## peak-endpoint-power

**无分母限制时的端点幂高问题**　开放问题 · 真值未定　[L-collatz-peak-endpoint-power](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-peak-endpoint-power)

开放问题，真值未知。轨道从正整数开始，每步将偶数减半，把奇数 x 变为 (3x+1)/2。任取 t≥1 步，两端为不同的奇数，均大于 1 且不被 3 整除。记较小端为 m，较大端为 n，要求 2n≤3m+1，全部内部点严格高于 n。令 P 为含两端和偶数点在内的全段最高值。是否存在统一正整数 c,d，使每一段都满足 P≤cmᵈ？两个方向均允许，不要求回程。反例须对每一对 c,d 给出符合条件且 P&gt;cmᵈ 的真段。

<details><summary>English statement and starting points</summary>

Open problem with unknown truth value. From a positive integer halve even inputs and send odd x to (3x+1)/2. Consider any segment of t≥1 steps whose distinct endpoints are odd integers greater than 1 and indivisible by 3. Write m and n for the smaller and larger endpoints. Require 2n≤3m+1 and all interior values strictly above n. Let P be the maximum over the entire segment, including endpoints and even values. Do there exist uniform positive integers c,d such that every segment satisfies P≤cmᵈ? Either orientation is allowed and no return is required. Refutation needs a qualifying segment with P&gt;cmᵈ for each pair c,d.

The question is open and its truth value is unknown. Consecutive odd steps multiply the state plus 1 by 3/2. Start by comparing the odd input count with the logarithm of the smaller endpoint or by deducting falls along a sequence of rises. For starts below 2¹⁸ a finite check found five peaks above m² and none above m³. This proves no uniform bound. Refutation requires beating every fixed power and coefficient. Large starts at fixed odd count do not suffice. A positive answer would control both arcs between the two least states of a cycle. Expressing the height in terms of the odd count would still require an estimate on the minimum.

</details>

**如何着手**　本题开放，真值未知。连续奇步会使状态加 1 后每次乘 3/2。可先尝试控制奇输入总数与较小端对数之比，或直接对多段爬升扣除偶步的回落。起点小于 2¹⁸ 的有限检查中，5 条弧的峰超过 m²，未见超过 m³。有限检查不证明统一界。要推翻题面须越过每个固定幂和系数，固定奇输入数的高入口构造达不到要求。正面可控制从整圈最低点和次低点切出的两弧，要以奇输入总数表示峰界仍需额外的最低点估计。

**已知切入点与缺口**

开放，真值未知。否定要对每个正整数 $c,d$ 构造一条满足 $G$ 且 $P>c m^d$ 的真弧。由 $P\le(3/2)^L(n+1)$ 可知若能对所有这样的弧证明 $L=O(\lg m)$，就已足够。固定 $L$ 的例子和未核实小入口的奇偶字都不能证伪此命题。应用到圈时两臂端点相同，故取两个上界的较大值即可，但 $m$ 与 $K$ 的关系需要额外估计。

固定 $m$ 时两个端点只有有限种选择，且此前不能经过终点，所以两端一旦固定，长度至多一种。若有反例族，$m$ 必须无界。有限核查从 $3\le x_0<2^{18}$ 的各奇数出发并跳过 3 的倍数，逐步比较当前已知的内部最小值与两个端点，直至首次 $x_t\le x_0$，这一步也纳入检查。所有起点均在 4096 步以内终止。满足条件的 96439 条弧中，5 条有 $P>m^2$，未见 $P>m^3$。一例为 $71\to61$，$t=51,P=4616>61^2$。该范围外的幂次界不能由这个计算推出。

若有统一的 $c,d$，非平凡本原圈从最低点 $m$ 和次低点 $n$ 切出的两段均可套用这个结论。原因是 $m$ 必奇，$m<Tm<2m$，而偶状态至少 $2m$，故 $n$ 也奇。奇步输出不被 3 整除且该性质随后保持，结合周期性即可。于是全圈最高点也至多 $cm^d$。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun i x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) i; let P : ℕ → ℕ → ℕ := fun t x => (Finset.range (t + 1)).sup (fun i => X i x); let G : ℕ → ℕ → Prop := fun t x => 0 < t ∧ 1 < x ∧ 1 < X t x ∧ x ≠ X t x ∧ x % 2 = 1 ∧ X t x % 2 = 1 ∧ x % 3 ≠ 0 ∧ X t x % 3 ≠ 0 ∧ 2 * max x (X t x) ≤ 3 * min x (X t x) + 1 ∧ (∀ i : ℕ, 0 < i → i < t → max x (X t x) < X i x); ∃ c d : ℕ, 0 < c ∧ 0 < d ∧ ∀ x t : ℕ, G t x → P t x ≤ c * (min x (X t x)) ^ d)
~~~

</details>

## peak-variable-prefix

**不同长度奇偶前缀的加权计数**　数学推导　[L-collatz-peak-variable-prefix](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-peak-variable-prefix)

在正整数上把偶数减半，把奇数 y 送到 (3y+1)/2。取有限正整数集 S，给每个 x∈S 一个非负整数 dₓ，记 wₓ 为从 x 出发前 dₓ 步的奇输入数。对每对不同的 x,y∈S，要求两者在模 2 的 min(dₓ,dᵧ) 次幂下不同余。证明对所有实数 z&gt;0，∑ z^{wₓ}/(1+z)^{dₓ}≤1。另证存在独立于 S 和所选长度的实数 r&gt;1，满足 r²⁰&lt;2¹⁹，并且只要每个 x∈S 都有 2^{dₓ}&lt;4·3^{wₓ}，便有 ∑ 1/r^{dₓ}≤4。两处求和都取遍 S。

<details><summary>English statement and starting points</summary>

On positive integers halve even inputs and send odd y to (3y+1)/2. Take a finite set S of positive integers and give each x in S a nonnegative integer dₓ. Let wₓ count odd inputs in the first dₓ steps from x. For each distinct x,y in S assume they are incongruent modulo 2 raised to min(dₓ,dᵧ). Prove that for every real z&gt;0 the sum of z^{wₓ}/(1+z)^{dₓ} is at most 1. Also prove that there is a real r&gt;1 independent of S and all the lengths with r²⁰&lt;2¹⁹ such that whenever every x in S has 2^{dₓ}&lt;4·3^{wₓ}, the sum of 1/r^{dₓ} is at most 4. Both sums are over S.

At fixed length each parity word occurs once on a full dyadic interval. First relate the common parity prefix of two starts to congruence modulo a power of 2. Extend words to a common maximum depth and check whether the sets of extensions overlap. The bound must have the same constant across all observation lengths. Applying separate fixed length estimates would introduce a factor for the number of layers. This is useful when testing prefixes on a rise with different window lengths at different starts. A short observed word that can prefix a longer one would require an overlap analysis.

</details>

**如何着手**　固定长度时，奇偶字在完整二进区间内各出现一次。先验证两起点的共同奇偶前缀与二进同余之间的对应，再把不同长度的字同时延长到最大深度，检查其延长集合是否相交。需要用同一常数处理全部观察长度，按长度分别应用固定长度估计会多出层数因子。该界可用于每个起点选择不同窗口的高峰前缀调查。若观察到的短字可能是其他长字的前缀，必须另行处理重叠。

**纸面推导**

两个不同的起点前 $d$ 个输入奇偶一致当且仅当它们模 $2^d$ 同余。事实上在奇偶一致的各步，差除 2，并可能再乘一个奇数 3，所以每步恰减少一个二进阶。条件保证一个点的指定字不能是另一点指定字的前缀。把这些字都延长到共同的最大长度，按每位奇给 $z/(1+z)$、偶给 $1/(1+z)$ 赋乘积权。各自所有延长的总权等于原权，且延长集合两两不交。全字总权 1 给第一式。若 $S$ 为空则两式直接成立。若某个深度为零，模 1 的条件使该点只能单独出现，延长论证也可用。

取 $z=12/7$，$r=(1+z)z^{-147/233}$。整数比较 $7^{86}12^{147}<19^{233}$ 和 $19^{4660}<2^{4427}(7^{86}12^{147})^{20}$ 给出 $r>1,\ r^{20}<2^{19}$。由 $3^{147}<2^{233}$，附加条件给 $3^{w_x+2}>2^{d_x}\ge3^{147d_x/233}$，所以每项至少为 $z^{-2}r^{-d_x}$，$z^2<4$，求和得到第二式。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun i x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) i; let W : ℕ → ℕ → ℕ := fun t x => ((Finset.range t).filter (fun i => X i x % 2 = 1)).card; ∃ r : ℝ, 1 < r ∧ r ^ 20 < 2 ^ 19 ∧ ∀ (S : Finset ℕ) (d : ℕ → ℕ), (∀ x ∈ S, 0 < x) → (∀ x ∈ S, ∀ y ∈ S, x ≠ y → x % 2 ^ (min (d x) (d y)) ≠ y % 2 ^ (min (d x) (d y))) → ((∀ z : ℝ, 0 < z → (∑ x ∈ S, z ^ (W (d x) x) / (1 + z) ^ (d x)) ≤ 1) ∧ ((∀ x ∈ S, 2 ^ (d x) < 4 * 3 ^ (W (d x) x)) → (∑ x ∈ S, 1 / r ^ (d x)) ≤ 4)))
~~~

</details>

## peak-excursion-sum

**多个高段的偶步损失与段外高奇输入**　数学推导　[L-collatz-peak-excursion-sum](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-peak-excursion-sum)

正整数上将偶数减半，把奇数 y 变为 (3y+1)/2。给定整数 1≤m≤D，取 A 步轨道 x₀ 至 x\_A，各状态至少为 m。前 A 个输入中有 K 个奇数，其中 H 个大于 D。选 r 个两两不交的半开区间 [u,v)，0≤u&lt;v≤A，要求 xᵤ≤D 且 u&lt;i≤v 时 xᵢ&gt;D。每段内的偶输入数记 U，另以 W 计所有段外大于 D 的奇输入。令 lg 以 2 为底，ln 为自然对数，γ=lg 3−1，d=lg(2(D+2)/(D+3))。置 Q=W−r+∑(lg((xᵥ+1)/(D+1))+dU)/γ，和按所选段计。证明 Q≤H 且 3m ln(2ᴬx\_A/(3ᴷx₀))+(1−m/(D+1))Q≤K。

<details><summary>English statement and starting points</summary>

On positive integers halve even inputs and send odd y to (3y+1)/2. Given integers 1≤m≤D, take a trajectory x₀ through x\_A with all states at least m. The A inputs include K odd values, of which H exceed D. Choose r disjoint half open intervals [u,v) with 0≤u&lt;v≤A. Require xᵤ≤D and xᵢ&gt;D for u&lt;i≤v. Let U count even inputs in each interval and W count odd inputs above D outside all intervals. Let lg have base 2 and ln be natural. Put γ=lg 3−1, d=lg(2(D+2)/(D+3)) and Q=W−r+∑(lg((xᵥ+1)/(D+1))+dU)/γ, summing over the intervals. Prove Q≤H and 3m ln(2ᴬx\_A/(3ᴷx₀))+(1−m/(D+1))Q≤K.

The product of the step ratios bounds the logarithmic correction by a sum of reciprocal odd inputs. Add 1 to the state, find the minimum loss in base 2 logarithmic height for each even step above the threshold, and count the odd inputs above the threshold in each rise. Supply both inequalities. The input that first crosses the threshold is still low. The highest rise alone would also omit high odd inputs elsewhere. The first bound can be combined with other estimates counting high inputs. The second applies even to open trajectories but cannot by itself rule out unbounded cycles.

</details>

**如何着手**　逐步乘积能用奇输入的倒数控制对数修正。先给状态加 1，计算超过阈值后每个偶步至少损失多少二进高度，再核对一段爬升有几个奇输入落在阈值之外。要证明两条不等式，切勿把首次越过阈值的输入误算为高点。只看最高一段还会漏掉段外的高奇输入。第一式可以接入其他带高点计数的估计，第二式对未闭合轨道也成立，单靠它不足以排除无界周期。

**纸面推导**

把各状态加 1。奇步的精确比为 $3/2$，偶步在输入 $y$ 时的比为 $(y+2)/(2(y+1))$。任一选段的第一步严格越过 $D$，故必为奇步。该段所有偶输入都不小于 $D+1$，每次使加 1 后的二进对数减少至少 $d$。若这段有 $J$ 个奇输入，则
$$
\lg((x_v+1)/(D+1))+dU\le\gamma J .
$$
半开段内恰有 $J-1$ 个高于 $D$ 的奇输入。各段不交，所以 $H=W+\sum(J-1)\ge Q$，包括空族。

乘上各步的 $2x_{i+1}/x_i$，去掉每个奇输入的因子 3 后取自然对数。每个奇输入 $y$ 对 $3m$ 倍自然对数的贡献为 $3m\ln(1+1/(3y))\le m/y$。低处奇输入至多贡献 1，高处至多 $m/(D+1)$。总和至多 $K-(1-m/(D+1))H$。由于 $m\le D$，代入 $H\ge Q$ 不改变所需方向，结论成立。

若在另有假设的特殊尺度上已知强于逐项计数的高日估计，第一式可直接用于该估计。例如全圈 $3m(\ln2)\Delta\le C(K-H)+B,\ C>0$ 时，可以得到 $3m(\ln2)\Delta+C Q\le CK+B$。这里未假定可以任意选择 $C,B$。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun i x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) i; let W : ℕ → ℕ → ℕ := fun t x => ((Finset.range t).filter (fun i => X i x % 2 = 1)).card; let lg : ℝ → ℝ := fun z => Real.log z / Real.log 2; let g : ℝ := lg 3 - 1; ∀ (x A m D : ℕ) (S : Finset ℕ) (u v : ℕ → ℕ), 0 < m → m ≤ D → (∀ i : ℕ, i ≤ A → m ≤ X i x) → (∀ k ∈ S, u k < v k ∧ v k ≤ A ∧ X (u k) x ≤ D ∧ (∀ i : ℕ, u k < i → i ≤ v k → D < X i x)) → (∀ i ∈ S, ∀ j ∈ S, i ≠ j → v i ≤ u j ∨ v j ≤ u i) → (let U : ℕ → ℕ := fun k => ((Finset.Ico (u k) (v k)).filter (fun j => X j x % 2 = 0)).card; let high := (Finset.range A).filter (fun i => X i x % 2 = 1 ∧ D < X i x); let Wout := (high.filter (fun j => ∀ k ∈ S, j < u k ∨ v k ≤ j)).card; let d := lg (2 * ((D : ℝ) + 2) / ((D : ℝ) + 3)); let Z : ℝ := ∑ k ∈ S, (lg (((X (v k) x : ℝ) + 1) / ((D : ℝ) + 1)) + d * (U k : ℝ)); let Q := Z / g + (Wout : ℝ) - (S.card : ℝ); Q ≤ (high.card : ℝ) ∧ 3 * (m : ℝ) * Real.log (((2 : ℝ) ^ A * (X A x : ℝ)) / ((3 : ℝ) ^ (W A x) * (x : ℝ))) + (1 - (m : ℝ) / ((D : ℝ) + 1)) * Q ≤ (W A x : ℝ)))
~~~

</details>

## peak-linear-loss

**加权轨道计数的线性亏损及其必要性**　数学推导　[L-collatz-peak-linear-loss](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-peak-linear-loss)

正整数上 T 将偶数减半，将奇数 x 送到 (3x+1)/2。给任意有限正整数集 S 上各点实权 f∈[0,1]。对 y∈S，取 f(y) 减去 S 中所有满足 T(x)=y 的 x 的权重之和，再与 0 取较大值。令 D 是这些值之和，Mₕ 是 S 中不超过 2ʰ 的点的权重之和。证明存在统一实数 r&gt;1、C,B&gt;0，r²⁰&lt;2¹⁹，使所有 S,f 和整数 h≥0 均有 Mₕ≤Crʰ+BhD。又证对每个实数 r&gt;1、C&gt;0 满足 r²⁰&lt;2¹⁹，及任意自然数 H，都存在 h&gt;H 和 S⊆[1,2ʰ]，使全取单位权时 Mₕ&gt;Crʰ+hD/20。

<details><summary>English statement and starting points</summary>

On positive integers T halves even inputs and sends odd x to (3x+1)/2. Give the points of any finite set S of positive integers weights f in [0,1]. For y in S take the positive part of f(y) minus the sum of f(x) over all x in S with T(x)=y. Let D be the sum of these positive parts and Mₕ the weight of points in S at most 2ʰ. Prove there exist uniform reals r&gt;1 and C,B&gt;0 with r²⁰&lt;2¹⁹ such that Mₕ≤Crʰ+BhD for all S,f and integers h≥0. Also prove that for every r&gt;1 and C&gt;0 with r²⁰&lt;2¹⁹ and every natural number H there exist h&gt;H and a set S in [1,2ʰ] for which unit weights give Mₕ&gt;Crʰ+hD/20.

Lowering the height by one binary digit at a time and accumulating pullback losses gives a quadratic term. Try separating starts with too many odd inputs so that the remaining bit lengths drop to a fixed fraction of h in one stage. In the opposite direction, start with halving chains having different odd parts to prevent overlap. Supply both an upper bound uniform over all weights and lower examples at arbitrarily large bit lengths. Finite tests on one segment do not determine the order of the loss. This controls low occupancy and negative moment tails on overlapping trajectories but gives no uniform upper bound on their peaks.

</details>

**如何着手**　把高度从 2ʰ 降到 2 的 h−1 次幂，再累加每层的拉回损失，会得到二次项。可尝试把奇输入过多的起点分离，使其余点的高度位数一次降到 h 的一个固定比例。反向可从不同奇部的减半链入手，防止它们互相重合。应给出对所有权重的统一上界和任意大位长的下界例子。单段有限实验无法确定损失的增长阶。结论可控制多条重合轨道的低处占用和高处负次矩，不给峰高的统一上界。

**纸面推导**

对正整数子集 $E$，令 $\nu(E)=\sum_{x\in S\cap E} f(x)$。因总质量不变，
$$
\nu(T^{-1}E)-\nu(E)=\nu(E^c)-\nu(T^{-1}E^c)\le D.
$$
确实，对 $S\cap E^c$ 内各靶点把入边合并后取正部，可得上界，支撑外的入边只使右侧差值更小。迭代得 $\nu(T^{-h}E)\le\nu(E)+hD$。

记 $w$ 为 $x$ 的前 $h$ 个输入中奇数的个数。取 $z=12/7$，$r=(1+z)z^{-147/233}$。下面三项可由整数乘幂直接核查
$$
3^{147}<2^{233},\quad
7^{86}12^{147}<19^{233},\quad
19^{4660}<2^{4427}(7^{86}12^{147})^{20}.
$$
故 $\theta=147\lg3/233<1,\ 1<r,\ r^{20}<2^{19}$。在 $1\le x\le2^h$ 内，各种长 $h$ 奇偶字各出现一次。两起点前若干步奇偶一致时，其差每步除 2 并可能乘一个奇数 3，故两个不同起点若有同一个完整字就模 $2^h$ 同余，不可能。总字数正好 $2^h$。于是 $\sum z^w=(1+z)^h$，满足 $w+2>147h/233$ 的起点数至多 $z^2r^h<4r^h$。

对其余起点展开每步的仿射关系。第 $i$ 步的加项对 $2^hT^h x$ 贡献至多 $2^i3^w$，所以
$$
T^h x\le3^w(x+2^h-1)/2^h\le2\cdot3^w\le(2/9)2^{\theta h}\le2^{\lfloor\theta h\rfloor}.
$$
当 $h\ge1$，令 $j=\lfloor\theta h\rfloor<h$。此时
$M_h\le M_j+hD+4r^h$。
取 $B=1/(1-\theta)$ 和 $C=4/(1-1/r)$。从 $M_0\le1$ 开始强归纳，$Bj+h\le Bh$ 且 $Cr^j+4r^h\le Cr^h$，上界得证。

对下界任取题设的 $r,C,H$。取足够大的整数 $k\ge1$ 使 $20k>H$ 且 $C r^{20k}<2^{19k-2}$，可行性来自 $r^{20}/2^{19}<1$。令 $h=20k$。把每个奇数 $y\in[2^{19k-1},2^{19k})$ 生成的 $y,2y,\ldots,2^k y$ 放入 $S$，全取单位权。奇部唯一，故共有 $a=2^{19k-2}$ 条不交链，且每个点在所需高度内。除每条链的最高点以外，其余各点都有来自本链的入边，所以 $D\le a$。即使另有奇数入边也只会使该上界更宽。于是
$$
M_h=(k+1)a>Cr^h+kD=Cr^h+hD/20.
$$
这证明损失的线性阶确实需要，未断言常数 $1/20$ 最优。

**两个应用。** 对有限族带非负权的真弧，把每个状态各次出现的权重汇总为 $g$。设最大汇总权为 $Q>0$。各弧内部相消，$g(y)-\sum_{Tx=y}g(x)$ 等于从 $y$ 开始的弧权减去终点下一步到 $y$ 的弧权，令这些差的正部总量为 $E$。对 $g/Q$ 使用上界再乘回 $Q$，得到低处占用至多 $QCr^h+BhE$。若 $Q=0$ 则平凡。

再把原权重的负次矩按 $[2^j,2^{j+1})$，$j\ge h$ 拆开，每段至多 $2^{-19j/20}(Cr^{j+1}+B(j+1)D)$。两组级数求和给出
$$
\sum_{\substack{x\in S\\x\ge2^h}} f(x)x^{-19/20}
\ll (r/2^{19/20})^h+(h+1)D\,2^{-19h/20}.
$$
常数独立于支撑和权重。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : Finset ℕ → (ℕ → ℝ) → Prop := fun S f => ∀ x ∈ S, 0 < x ∧ 0 ≤ f x ∧ f x ≤ 1; let D : Finset ℕ → (ℕ → ℝ) → ℝ := fun S f => ∑ y ∈ S, max (0 : ℝ) (f y - ∑ x ∈ S.filter (fun x => T x = y), f x); let M : Finset ℕ → (ℕ → ℝ) → ℕ → ℝ := fun S f h => ∑ x ∈ S.filter (fun x => x ≤ 2 ^ h), f x; (∃ r C B : ℝ, 1 < r ∧ r ^ 20 < 2 ^ 19 ∧ 0 < C ∧ 0 < B ∧ ∀ (S : Finset ℕ) (f : ℕ → ℝ) (h : ℕ), V S f → M S f h ≤ C * r ^ h + B * (h : ℝ) * D S f) ∧ (∀ r C : ℝ, 1 < r → r ^ 20 < 2 ^ 19 → 0 < C → ∀ H : ℕ, ∃ (S : Finset ℕ) (h : ℕ), H < h ∧ (∀ x ∈ S, 0 < x ∧ x ≤ 2 ^ h) ∧ C * r ^ h + (h : ℝ) * D S (fun _ => 1) / 20 < M S (fun _ => 1) h))
~~~

</details>

## peak-crossing-count

**跨同一切口的低端弧有对数节省**　数学推导　[L-collatz-peak-crossing-count](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-peak-crossing-count)

从正整数出发，偶数减半，奇数 y 变为 (3y+1)/2，走 N 步得状态 x₀ 至 x\_N。令 K 为前 N 个输入的奇数个数。给定正整数 M 和非负整数 c，选 d 个互不相同的时刻对 (i,j)，每对满足 0≤i≤c&lt;j≤N。要求两端 xᵢ,xⱼ 都是区间 [M,3M) 内的奇数，并且当 i&lt;k&lt;j 时 xₖ 严格大于两端。证明 d ln(d+1)≤10K，其中 ln 为自然对数。各对可以共用端点，不要求整段轨道各点互异或具有周期性。

<details><summary>English statement and starting points</summary>

Start at a positive integer, halve even inputs, and send odd y to (3y+1)/2. Write x₀ through x\_N for the resulting states after N steps and let K count odd inputs in those steps. Fix a positive integer M and a nonnegative integer c. Choose d distinct index pairs (i,j) with 0≤i≤c&lt;j≤N. For each pair require both xᵢ and xⱼ to be odd and in [M,3M), and every xₖ with i&lt;k&lt;j to exceed both endpoints. Prove d ln(d+1)≤10K, where ln is the natural logarithm. Pairs may share endpoints. Neither distinct states throughout the trajectory nor periodicity is required.

Crossing intervals through a common cut would force contradictory height comparisons. Arrange the intervals by inclusion and discard repeated endpoint times separately on each side. Join adjacent endpoints and compare the power of 3 from the odd count with the power of 2 from the duration on each short segment. Account for both the variation of the endpoint logarithms and the additive corrections along the actual trajectory. Counting endpoints alone would give only a linear bound. The result controls overlap of arcs in one height band. It does not bound the peak on an individual long arc.

</details>

**如何着手**　同一切口两侧的区间若交叉，会给出互相矛盾的高度比较。先据此把区间排成包含链，并删去两侧重复的端点时刻。依次连接相邻端点，对这些小段分别比较 3 的奇输入数次幂和 2 的步数次幂。需要把两侧的对数变化和真轨道的加性修正一起计入，单纯数端点只给线性界。成功后可控制同高度带中相互重叠的低端弧数量，仍未给出单条长弧的峰高估计。

**纸面推导**

若 $d=0$ 结论平凡。若 $d=1$，左端作为奇输入给 $K\ge1$，亦可。以下 $d\ge2$。

任意两对之间不能出现 $i<k<j<l$ 的交叉。否则 $(i,j)$ 要求 $x_k>x_j$，$(k,l)$ 又要求 $x_j>x_k$。由于所有区间都跨过同一切口，任意两个必按包含关系可比。按从外向内排列，左端时刻不减，右端时刻不增。每侧删去重复时刻后，状态值均严格增大，因为新端点属于外层内部。尤其两侧不同的时刻各至多 $2M$ 个。左侧不同时刻有 $a$ 个，右侧有 $b$ 个，置 $s=a+b-2$。每收缩一次至少改变一侧的端点，故 $1\le d-1\le s\le4M$。

每侧按时刻递增连接相邻的不同时刻，得 $s$ 个互不重叠的半开段。左侧均止于 $c$ 或更早，右侧均始于 $c$ 之后，且这些段都在最外层内，状态值至少为 $M$。一小段两端依时序为 $u,v$，长 $l\ge1$，有 $w\ge1$ 个奇输入，因为起点奇。全部小段的奇输入数之和至多 $K$。逐步乘积表明
$$
\ln(v/u)=\ln(3^w/2^l)+R,\qquad
0\le R\le w/(3M).
$$
两个幂不同。若 $2^l>3^w$，则 $\ln(2^l/3^w)\ge\ln(1+3^{-w})\ge3^{-w}/2$。反之 $\ln(3^w/2^l)\ge1-2^l/3^w\ge3^{-w}$。因此对每段都有
$$
3^{-w}/2\le |\ln(v/u)|+w/(3M).
$$
每侧单调，故两侧所有 $|\ln(v/u)|$ 的和至多 $2\ln3$。令 $z=K/s\ge1$。由算术几何平均及 $s\le4M$，
$$
s3^{-z}\le\sum3^{-w}\le4\ln3+2K/(3M)\le4\ln3+8z/3\le9z.
$$
所以 $d+1\le s+2\le11z3^z$，$\ln(d+1)\le\ln11+\ln z+z\ln3\le5z$。再由 $d\le2s$ 得 $d\ln(d+1)\le10K$。

**与入选弧的关系。** 满足 $G$ 且较小端在 $[M,2M)$ 时，较大端至多 $(3(2M-1)+1)/2<3M$，所以这一界直接适用。没有用分母限制，也无需假定两个端点不同。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun i x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) i; let W : ℕ → ℕ → ℕ := fun t x => ((Finset.range t).filter (fun i => X i x % 2 = 1)).card; ∀ (x N M c : ℕ) (S : Finset (ℕ × ℕ)), 0 < x → 0 < M → (∀ z ∈ S, z.1 ≤ c ∧ c < z.2 ∧ z.2 ≤ N ∧ M ≤ X z.1 x ∧ X z.1 x < 3 * M ∧ M ≤ X z.2 x ∧ X z.2 x < 3 * M ∧ X z.1 x % 2 = 1 ∧ X z.2 x % 2 = 1 ∧ (∀ i : ℕ, z.1 < i → i < z.2 → max (X z.1 x) (X z.2 x) < X i x)) → (S.card : ℝ) * Real.log ((S.card : ℝ) + 1) ≤ 10 * (W N x : ℝ))
~~~

</details>
