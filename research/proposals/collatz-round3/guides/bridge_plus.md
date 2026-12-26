# 开弧的错位、闭表的相位与重抽的代价

[全辑索引](../README.md) · [由真实首达弧到周期点有界](bridge.md) · [同一末点上的多条首达弧](bridge_extra.md)

本页列出数学题面和研究提示。折叠的 Lean 部分是需要证明的命题类型。条件定理只证明显式前提下的结论。

- [带有任意错位的首达时钟高度预算](#bridge-offset-budget)　数学推导
- [同一末点同一奇步数下取整和的最小间隔](#bridge-code-distance)　数学推导
- [同一末点两条近闭合记录的奇步差代价](#bridge-offset-pair)　数学推导
- [固定正一错位的真实首达是否只出现有限次](#bridge-unit-layer)　开放问题 · 真值未定
- [部分日期缺失时的大相位次数和分母约束](#bridge-phase-loss)　数学推导
- [同一非整闭表在多重二进切口上仅需删去短区段](#bridge-phase-window)　数学推导
- [在不等容量下保单格均值并控制同行同列的联合舍入](#bridge-random-rounding)　数学推导
- [同一批配对删去行列后两端二阶矩的分摊下界](#bridge-deletion-budget)　数学推导
- [保持两端边缘的子流补全与剩余质量熵界](#bridge-residual-entropy)　数学推导
- [分档配对费用与重抽信息量的逐表双向转换](#bridge-dyadic-lift)　数学推导

在快捷步 $T$ 下，从奇数 $h<x<2h$ 首次降到 $h\equiv3\bmod4$，此前所有值均大于 $h$，记为一条记录。$V=(3h+1)/2$，$J=(V-x)/2$，$K$ 为含末点在内的奇数个数，$n$ 为到达步数。迭代的第零项为起点，自然数含零。把到达后的一步也算进乘积，令 $c=\sum_{u\ {\rm 奇}}\ln(1+1/(3u))$，有
$$
 K\ln3+c-(n+1)\ln2=\ln(V/x),\qquad 0<c\le K/(3h).
$$
用的是每步的实际倍率。只在 $J=0$ 时闭合。正周期点统一有界记作 F₃。

另用实数仿射闭表检验如何识别整性。选择每一步的分支后，实数递推可单独成立，表中数值未必为整数。最后一组有限表问题研究如何从同一批真实成功配对，按给定边缘构造联合抽样。应用时行列可以取为同圈的日对，报告是两端必须匹配的记录，命中必须以真实整数关系检验。有限表结论自身不产生命中。

## bridge-offset-budget

**带有任意错位的首达时钟高度预算**　数学推导　[L-collatz-bridge-offset-budget](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-bridge-offset-budget)

快捷步 T 偶时折半，奇时取 (3x+1)/2。对 h≥3 且 h≡3 模 4，取奇数 h&lt;x&lt;2h。令 xᵢ=Tⁱx，若 xₙ=h 且此前都大于 h，就记下 (x,n)，n≥1。记 K 为 x₀ 至 xₙ 中奇数的个数，V=(3h+1)/2，J=(V−x)/2。证明 h≤(K+4|J|)3ᴷ，且若 3ᴷ&lt;2ⁿ⁺¹，则 3J&lt;K。两结论都允许负错位和零错位，n 为真实到达时间。

<details><summary>English statement and starting points</summary>

Let T halve evens and send odd x to (3x+1)/2. For h≥3 congruent to 3 modulo 4, take odd h&lt;x&lt;2h. Write xᵢ=Tⁱx. Record (x,n) for n≥1 when xₙ=h and xᵢ&gt;h for every i&lt;n. Let K count the odd entries from x₀ through xₙ, V=(3h+1)/2 and J=(V−x)/2. Prove h≤(K+4|J|)3ᴷ and, if 3ᴷ&lt;2ⁿ⁺¹, also 3J&lt;K. Both conclusions allow negative and zero offsets. The exponent uses the actual arrival time n.

Include the step from the endpoint and compare the logarithmic correction with ln(V/x). Bound the clock gap on either side using separation of integers, then estimate the correction available to a positive offset. Prove both claims or give a genuine violating record. Unbounded endpoints at fixed offset would force unbounded odd counts. An exponential bound gives no common cutoff across counts.

</details>

**如何着手**　把末点再走一步，比较乘积的对数修正与 ln(V/x)。先将两侧钟差分别用相邻整数的间距估计，再判断正错位能占用多少修正。交付同时含两种符号的证明或给出违反其中一项的真记录。固定错位若在无界末点出现，奇数个数也必须无界。指数高度上界不足以给所有奇步数同一个截止。

**纸面推导**

令 $a=2^{n+1}$，$d=3^K$，两者奇偶不同。若 $a<d$，则 $|\ln(a/d)|\ge1/d$。若 $a>d$，则 $\ln(a/d)\ge\ln(1+1/d)\ge1/(d+1)\ge1/(2d)$。由乘积恒等式，
$$
 1/(2d)\le|\ln(a/d)|\le K/(3h)+2|J|/h .
$$
故有第一界。若 $a>d$ 且 $J>0$，则 $K/(3h)\ge c>\ln(V/x)\ge2J/V>J/h$。若 $J\le0$，用 $K>0$ 即可。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let Arc : ℕ → ℕ → ℕ → Prop := fun h x n => h < x ∧ x < 2 * h ∧ x % 2 = 1 ∧ 0 < n ∧ X n x = h ∧ ∀ i < n, h < X i x; let O : ℕ → ℕ → Finset ℕ := fun x n => (Finset.range (n + 1)).filter (fun i => X i x % 2 = 1); let D : ℕ → ℕ → ℕ := fun h x => Nat.dist ((3 * h + 1) / 2) x; ∀ h x n : ℕ, 3 ≤ h → h % 4 = 3 → Arc h x n → let k := (O x n).card; h ≤ (k + 2 * D h x) * 3 ^ k ∧ (3 ^ k < 2 ^ (n+1) → 3 * ((3 * h + 1) / 2) < 3 * x + 2 * k))
~~~

</details>

## bridge-code-distance

**同一末点同一奇步数下取整和的最小间隔**　数学推导　[L-collatz-bridge-code-distance](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-bridge-code-distance)

快捷步 T 偶时折半，奇时取 (3x+1)/2。对 h≥3 且 h≡3 模 4，取奇数 h&lt;x&lt;2h。令 xᵢ=Tⁱx，若 xₙ=h 且此前都大于 h，就记下 (x,n)，n≥1。记 K 为 x₀ 至 xₙ 中奇数的个数，V=(3h+1)/2，J=(V−x)/2。记 I 为对这些奇数 u 求 ⌊8Kh/(3u)⌋ 的总和。同一 h 和同一 K 的两条不同记录，其 I 相差严格超过 6K。因此每个非负整数 w 至多与一条记录的 I 相差不超过 3K。

<details><summary>English statement and starting points</summary>

Let T halve evens and send odd x to (3x+1)/2. For h≥3 congruent to 3 modulo 4, take odd h&lt;x&lt;2h. Write xᵢ=Tⁱx. Record (x,n) for n≥1 when xₙ=h and xᵢ&gt;h for every i&lt;n. Let K count the odd entries from x₀ through xₙ, V=(3h+1)/2 and J=(V−x)/2. Sum ⌊8Kh/(3u)⌋ over those odd entries u to get I. Prove that distinct records at the same h and K have I values differing by strictly more than 6K. Hence each nonnegative integer w lies within 3K of at most one such I.

First arrival forces distinct entrances. Subtract the two product identities and split according to equality of step counts. For different counts check the margin near a factor of two. Establish the uniform spacing and error radius or produce a counterexample with the same endpoint and odd count. The result distinguishes entrances with noisy data but does not ensure that any given reading is realizable.

</details>

**如何着手**　从首达唯一性得到不同的入口。将两个乘积公式相减，分别考察步数相等和步数不同两种情况。在后一种情况，必须核对接近两倍入口时的最小余量。交付统一间隔与纠错半径，或同末点同奇数数目的反例。此题能在只给带噪取整和时区分入口，未保证每个读数都有合法实现。

**纸面推导**

首达时间由入口决定，故两入口 $x,y$ 不同。单条弧上的数互异，否则把较晚一次出现后的余段接到较早一次，会提前命中 $h$。设 $L=\sum1/(3u)$，由 $0\le t-\ln(1+t)\le t^2/2$ 得 $0\le L-c\le1/(18(h-1))<1/(8h)$，这里用 $\sum_{u\ge h}u^{-2}\le1/(h-1)$。又 $0\le L-I/(8Kh)<1/(8h)$。两误差相减给 $|c-I/(8Kh)|<1/(8h)$。
相减后两条修正之差为 $\ln(y/x)+(n-m)\ln2$。若 $n=m$，奇入口之差至少 2，故绝对值超过 $1/h$。否则绝对值至少 $\ln((2h+2)/(2h-1))\ge3/(2h+2)>1/h$。两份误差合计不足 $1/(4h)$，从而 $|I-I'|>6K$。三角不等式给最后结论。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let Arc : ℕ → ℕ → ℕ → Prop := fun h x n => h < x ∧ x < 2 * h ∧ x % 2 = 1 ∧ 0 < n ∧ X n x = h ∧ ∀ i < n, h < X i x; let O : ℕ → ℕ → Finset ℕ := fun x n => (Finset.range (n + 1)).filter (fun i => X i x % 2 = 1); let D : ℕ → ℕ → ℕ := fun h x => Nat.dist ((3 * h + 1) / 2) x; ∀ h x n : ℕ, 3 ≤ h → h % 4 = 3 → Arc h x n → ∀ y m : ℕ, Arc h y m → (x ≠ y ∨ n ≠ m) → (O x n).card = (O y m).card → let k := (O x n).card; let I : ℕ → ℕ → ℕ := fun u l => ∑ i ∈ O u l, (8 * k * h) / (3 * X i u); 6 * k < Nat.dist (I x n) (I y m) ∧ (∀ w : ℕ, Nat.dist (I x n) w ≤ 3 * k → 3 * k < Nat.dist (I y m) w))
~~~

</details>

## bridge-offset-pair

**同一末点两条近闭合记录的奇步差代价**　数学推导　[L-collatz-bridge-offset-pair](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-bridge-offset-pair)

快捷步 T 偶时折半，奇时取 (3x+1)/2。对 h≥3 且 h≡3 模 4，取奇数 h&lt;x&lt;2h。令 xᵢ=Tⁱx，若 xₙ=h 且此前都大于 h，就记下 (x,n)，n≥1。记 K 为 x₀ 至 xₙ 中奇数的个数，V=(3h+1)/2，J=(V−x)/2。同一 h 的两条不同记录分别有步数 n,m，奇数个数 K,L，两个错位绝对值均≤非负整数 R，且 K+L+8R&lt;h。证明 K=L 时 n=m。若 K&gt;L 则 n&gt;m 且 h≤(K+L+8R)3^(K−L)。

<details><summary>English statement and starting points</summary>

Let T halve evens and send odd x to (3x+1)/2. For h≥3 congruent to 3 modulo 4, take odd h&lt;x&lt;2h. Write xᵢ=Tⁱx. Record (x,n) for n≥1 when xₙ=h and xᵢ&gt;h for every i&lt;n. Let K count the odd entries from x₀ through xₙ, V=(3h+1)/2 and J=(V−x)/2. For two distinct records at one h write the step counts as n,m and odd counts as K,L. Both offsets have absolute value at most a nonnegative integer R and K+L+8R&lt;h. Prove that K=L implies n=m. If K&gt;L then n&gt;m and h≤(K+L+8R)3^(K−L).

Subtract the product identities at one endpoint while retaining the step difference. Check whether the error enforces compatible orders before comparing integer powers. Prove the assertions or exhibit a pair meeting the strict height condition. Only the difference of odd counts enters the exponent. This does not assert uniqueness of the entrance when both counts agree.

</details>

**如何着手**　同末点的乘积式相减，保留真实步数差。先检查小误差是否能保证步数和奇数个数同向排序，再比较两整数幂的距离。证明全参数结论，或找出同末点且满足严格高度条件的反例。相较于单弧预算，指数只依赖奇数个数之差。未给出相同两种步数时的入口唯一性。

**纸面推导**

令 $B=K+L+8R$。两入口之差至多 $4R$。相减后得
$$
 |(n-m)\ln2-(K-L)\ln3|\le(K+L)/(3h)+4R/h\le B/(2h)<1/2.
$$
因为 $\ln2,\ln3>1/2$，$K=L$ 时 $n=m$，$K>L$ 时必有 $n>m$。后一种情况下，$2^{n-m}$ 与 $d=3^{K-L}$ 是不同正整数，故对数差的绝对值至少 $\ln(1+1/d)\ge1/(2d)$。两界合并即得。

**两条真实首达共用一个末点。** 取 $h=7300567$。下表同时检验本题和 [bridge-code-distance](#bridge-code-distance)，其中 $I$ 是把含末点的每个奇数 $u$ 对应的 $\lfloor8Kh/(3u)\rfloor$ 相加。

| 入口 $x$ | 首达步数 $n$ | 含末点的奇数个数 $K$ | 错位 $J$ | 取整和 $I$ |
|---:|---:|---:|---:|---:|
| 11381417 | 26 | 17 | −215283 | 192 |
| 11381415 | 26 | 17 | −215282 | 368 |

逐步计算 $T^j x$，两行在 $0\le j<26$ 均严格大于 $h$，第 26 步才到 $h$。取 $R=215283$，则 $K+L+8R=1722298<h$，两入口不同而首达步数相同。取整和相差 $176>102=6K$。这里两条记录的错位都非零。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let Arc : ℕ → ℕ → ℕ → Prop := fun h x n => h < x ∧ x < 2 * h ∧ x % 2 = 1 ∧ 0 < n ∧ X n x = h ∧ ∀ i < n, h < X i x; let O : ℕ → ℕ → Finset ℕ := fun x n => (Finset.range (n + 1)).filter (fun i => X i x % 2 = 1); let D : ℕ → ℕ → ℕ := fun h x => Nat.dist ((3 * h + 1) / 2) x; ∀ h x n : ℕ, 3 ≤ h → h % 4 = 3 → Arc h x n → ∀ y m R : ℕ, Arc h y m → (x ≠ y ∨ n ≠ m) → D h x ≤ 2 * R → D h y ≤ 2 * R → let k := (O x n).card; let l := (O y m).card; k + l + 8 * R < h → (k = l → n = m) ∧ (l < k → m < n ∧ h ≤ (k + l + 8 * R) * 3 ^ (k - l)))
~~~

</details>

## bridge-unit-layer

**固定正一错位的真实首达是否只出现有限次**　开放问题 · 真值未定　[L-collatz-bridge-unit-layer](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-bridge-unit-layer)

开放问题，真值未知。取整数 h≥3 且 h≡3 模 4，奇数 x 满足 h&lt;x&lt;2h 和 3h+1=2x+4。对正整数，T 偶时减半，奇时取 (3x+1)/2。考虑所有正整数 n 使 Tⁿx=h 且 Tⁱx&gt;h 对每个 0≤i&lt;n 成立。是否存在一个非负整数 M 使所有这些三元组都满足 h≤M？

<details><summary>English statement and starting points</summary>

Open problem, truth unknown. Take an integer h≥3 congruent to 3 modulo 4 and an odd integer x with h&lt;x&lt;2h and 3h+1=2x+4. On positive integers T halves evens and sends odd x to (3x+1)/2. Consider all positive integers n with Tⁿx=h and Tⁱx&gt;h for every 0≤i&lt;n. Is there a nonnegative integer M such that every such triple has h≤M?

Open problem, truth unknown. Substitute x=3(h−1)/2 into the affine expansion along the actual parity word. A fixed word gives at most one h, leaving unbounded lengths to control. Up to h=4000000 only the path from 9 to 7 was found. Prove a uniform bound or its existence. A disproof requires admissible first arrivals at unbounded h and would contradict uniform vanishing of the weighted arc mass. A unit offset by itself does not close a cycle.

</details>

**如何着手**　开放问题，真值未知。先把入口改写成 x=3(h−1)/2，再对实际走过的奇偶字展开仿射式。每个固定字至多给一个 h，但仍须控制字长趋于无穷的情况。h 不超过 400 万时只找到 9 到 7 这一例。正解须给统一上界或证明这样的上界存在。反驳须给 h 无界的合格首达，会推翻开弧相位总权一致趋零的猜想。错位为正一的首达本身并不使轨道闭合。

**已知切入点与缺口**

**开放，真值未知。** 枚举 h=3,7,…,3999999，代入 x=3(h−1)/2，丢弃 x≤h，迭代至第一次到达不超过 h 的值。此范围内每条均在 226 步内停止，等于 h 的只有 9→14→7。单条轨道若降到 h 以下，日后再达 h 也不符合题意。若 h 被 3 整除，则不可能有这样的记录。因为奇步输出模 3 为 2，偶步保持与 3 互素，所以从第一个奇步以后均与 3 互素。

若前 n 次输入中有 w 个奇数，沿给定字有 2ⁿh=3^w x+c，c 为该字决定的非负整数。于是 (2^(n+1)−3^(w+1))h=2c−3^(w+1)。系数非零，固定字至多给一个高度。再由错位高度预算得 h≤(w+5)3^(w+1)，所以无界族的奇输入数也必须无界。两项限制尚不能统一排除长字。

若有无界例族，在开弧总权实验中取包含该记录的时间上限并选 a(x)=n+1。由给定乘积公式和取整估计，放大后的误差绝对值至多 h ln((x+2)/x)+1/8≤2+1/8。确实，对各奇项 u，1/(3u) 与 ln(1+1/(3u)) 的差之和至多 1/(18(h−1))，因为首达段没有重复。相同倒数和与 ∑⌊8Kh/(3u)⌋/(8Kh) 的差不足 1/(8h)，两误差同向。故该单项的 1/(1+16Z²) 有固定正下界，足以否定总权一致趋零。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let Arc : ℕ → ℕ → ℕ → Prop := fun h x n => h < x ∧ x < 2 * h ∧ x % 2 = 1 ∧ 0 < n ∧ X n x = h ∧ ∀ i < n, h < X i x; ∃ M : ℕ, ∀ h x n : ℕ, 3 ≤ h → h % 4 = 3 → Arc h x n → 3 * h + 1 = 2 * x + 4 → h ≤ M)
~~~

</details>

## bridge-phase-loss

**部分日期缺失时的大相位次数和分母约束**　数学推导　[L-collatz-bridge-phase-loss](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-bridge-phase-loss)

设 Q 是正奇数，n 为非负整数。取非负整数 u₀,…,uₙ 与 n 个二进位 sᵢ，使 2uᵢ₊₁=3^sᵢ uᵢ+sᵢQ。假定每个 uᵢ/Q 都非整数，记其到最近整数的距离为 dᵢ。令 k 数 1 的个数，a 数满足 dᵢ₊₁&gt;1/4 的步，b 数同时满足 sᵢ=1 和 dᵢ&gt;1/4 的步。证明 2^(n+1)3ᵇ≤(Q−1)^(a+1)3ᵏ。若 dₙ=d₀，另证 2ⁿ3ᵇ≤(Q−1)ᵃ3ᵏ。

<details><summary>English statement and starting points</summary>

Let Q be a positive odd integer and n a nonnegative integer. Take nonnegative integers u₀,…,uₙ and n bits sᵢ satisfying 2uᵢ₊₁=3^sᵢ uᵢ+sᵢQ. Assume every uᵢ/Q is nonintegral and let dᵢ be its distance to the nearest integer. Let k count ones, a count steps with dᵢ₊₁&gt;1/4 and b count steps with both sᵢ=1 and dᵢ&gt;1/4. Prove 2^(n+1)3ᵇ≤(Q−1)^(a+1)3ᵏ. If dₙ=d₀ also prove 2ⁿ3ᵇ≤(Q−1)ᵃ3ᵏ.

The quarter threshold test measures the distance of twice the next phase to the integers. An odd branch starting at a large phase also improves the bound on the tripled phase. Track large arrivals and large odd departures separately, then use the denominator for the initial and final distances. Establish both bounds or give an integer table violating one. When all observed arrivals are small, the number of missing arrivals bounds a from above. The estimate needs no closure and does not ensure a positive fraction of large phases.

</details>

**如何着手**　原来的四分之一判别用两倍下一相位到整数的距离，来限制每一步增长。若本步选奇分支且起点相位已大，三倍相位到整数的距离还可再缩小。逐步分别记录大相位的出发与到达，最后使用分母控制初末非零距离。请给出两项界的证明或满足全部整式的反例。若一批观测都小，可把缺测位置总数用作 a 的上界。该估计不要求段闭合，也不保证检测到正比例的大相位。

**纸面推导**

写 ‖y‖ 为到最近整数的距离，记 Dᵢ=Qdᵢ。由 Q 为奇数及非整，1≤Dᵢ≤(Q−1)/2。令 Bᵢ=Q‖2uᵢ₊₁/Q‖=Q‖3^sᵢ uᵢ/Q‖，等号由递推成立。若 dᵢ₊₁≤1/4，则 Bᵢ=2Dᵢ₊₁。否则 Bᵢ=Q−2Dᵢ₊₁≥1 且 2Dᵢ₊₁≤(Q−1)Bᵢ。

一般有 Bᵢ≤3^sᵢ Dᵢ。若 sᵢ=1 且 dᵢ>1/4，则 Bᵢ≤|Q−3Dᵢ|≤Dᵢ，最后一步用 Q/4<Dᵢ<Q/2。于是对相应的两个指示数 aᵢ,bᵢ 有 2Dᵢ₊₁·3^bᵢ≤(Q−1)^aᵢ·3^sᵢ Dᵢ。连乘并约去正的中间项，得 2ⁿ3ᵇDₙ≤(Q−1)ᵃ3ᵏD₀。利用 Dₙ≥1 和 2D₀≤Q−1 得第一式，等距离时直接约去得第二式。空段按积为 1 同样适用。

若所有到达日都通过四分之一检验，a=0，第一式直接给出分母下界。对原来只记大到达的闭表乘积，还可保留每个大到达处的精确比值 2Dᵢ₊₁/(Q−2Dᵢ₊₁)，替换上面的 Q−1 得更精细的式子。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (∀ (Q n : ℕ) (u s : ℕ → ℕ), 0 < Q → Q % 2 = 1 → (∀ i < n, s i ≤ 1 ∧ 2 * u (i+1) = 3 ^ s i * u i + s i * Q) → let d : ℕ → ℕ := fun i => min (u i % Q) (Q - u i % Q); (∀ i ≤ n, 0 < d i) → let a := ((Finset.range n).filter (fun i => Q < 4 * d (i+1))).card; let b := ((Finset.range n).filter (fun i => s i = 1 ∧ Q < 4 * d i)).card; let k := ∑ i ∈ Finset.range n, s i; 2 ^ (n+1) * 3 ^ b ≤ (Q-1) ^ (a+1) * 3 ^ k ∧ (d n = d 0 → 2 ^ n * 3 ^ b ≤ (Q-1) ^ a * 3 ^ k))
~~~

</details>

## bridge-phase-window

**同一非整闭表在多重二进切口上仅需删去短区段**　数学推导　[L-collatz-bridge-phase-window](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-bridge-phase-window)

取整数 n≥9，Q=2·4ⁿ−3ⁿ，分支字 s 为 10 重复 n 次后添一个 0，从第 0 位起。证明存在正整数 u₀,…,u₂ₙ，令 u₂ₙ₊₁=u₀ 后每步满足 2uᵢ₊₁=3^sᵢ uᵢ+sᵢQ，且所有 uᵢ/Q 非整。第 0 至 2n 项到最近整数的距离之和至多 6，恰有 6 项距离大于 1/4。对非负整数 i,b，若 i≥8 且 i+b≤2n，取 z 为偶下标的 1 或奇下标的 2，须同时有 |uᵢ/Q−z|&lt;1/4 和 uᵢ≡Qz 模 2ᵇ。

<details><summary>English statement and starting points</summary>

Take an integer n≥9, Q=2·4ⁿ−3ⁿ and the bit string s consisting of n copies of 10 followed by 0, indexed from zero. Prove there are positive integers u₀,…,u₂ₙ with u₂ₙ₊₁=u₀ satisfying 2uᵢ₊₁=3^sᵢ uᵢ+sᵢQ and with all uᵢ/Q nonintegral. The distances to the nearest integer over indices 0 through 2n must sum to at most 6 and exactly six must exceed 1/4. For all integers i,b≥0 with i≥8 and i+b≤2n, let z be 1 for even i and 2 for odd i. Require both |uᵢ/Q−z|&lt;1/4 and uᵢ congruent to Qz modulo 2ᵇ.

Compose a 10 block and follow the contraction of deviations from the integer orbit 1,2. After closure multiply deviations by Q and count their factors of two. Check the nearest integer separately at the first few dates. Construct one table per n satisfying every bit depth and distance condition or rule out an n. This tests the cost of omitting short segments near the ends. With b much smaller than n most dates can pass both a b bit test and a distance test. No new integer cycle follows.

</details>

**如何着手**　先把 10 两步合并，考察它与整数轨道 1、2 之间的偏差如何缩小。闭合后将每个偏差乘 Q，直接数其二因子，另查最初几项究竟靠近哪个整数。交付须让同一张表满足全部位数和距离条件，或证明某个 n 不可能。这样可辨认遗漏两端短区段的风险。若窗口长度 b 远小于 n，核对前 b 位并检查实距离仍可在多数日期通过。它没有给出正整数新圈。

**纸面推导**

令 r=3/4，c=1/(2−rⁿ)。由 n≥9 得 1/2<c<13/25，后一个比较等价于 rⁿ<1/13，由 13·3⁹<4⁹ 验证。指定
u₂ⱼ/Q=1−crʲ（0≤j≤n），u₂ⱼ₊₁/Q=2−3crʲ/2（0≤j<n）。因 Qcrʲ=3ʲ4^(n−j)，这些分子全部是正整数。两种偏差均严格介于 0 与 1，故各项非整。直接代入得每个 10 块的递推，末项 1−crⁿ=2(1−c)，再折半恰好闭合。距离和不超过两种偏差之和，至多 (5/2)c/(1−r)<6。

偏差 w 在 (0,1) 时，距离大于 1/4 当且仅当 1/4<w<3/4。偶数项的 crʲ 在 j=0,1,2 通过此双边条件，j≥3 时至多 (13/25)(3/4)³<1/4。奇数项的 3crʲ/2 在 j=0 时超过 3/4，j=1,2,3 时介于两个阈值之间，j≥4 时至多 (3/2)(13/25)(3/4)⁴<1/4。故总共六项。i≥8 后两种偏差均小于 1/4。分子偏差在偶下标 i=2j 时是 3ʲ2^(2n−2j)，在奇下标 i=2j+1 时是 3^(j+1)2^(2n−2j−1)。二者均含因子 2^(2n−i)，故所有容许的 b 同时满足同余。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (∀ n : ℕ, 9 ≤ n → let Q := 2 * 4 ^ n - 3 ^ n; let s : ℕ → ℕ := fun i => if i < 2 * n ∧ i % 2 = 0 then 1 else 0; ∃ u : ℕ → ℕ, u (2 * n + 1) = u 0 ∧ (∀ i ≤ 2 * n, 0 < u i ∧ u i % Q ≠ 0 ∧ 2 * u (i + 1) = 3 ^ s i * u i + s i * Q) ∧ let d : ℕ → ℕ := fun i => min (u i % Q) (Q - u i % Q); ((Finset.range (2 * n + 1)).filter (fun i => Q < 4 * d i)).card = 6 ∧ (∑ i ∈ Finset.range (2 * n + 1), d i) ≤ 6 * Q ∧ (∀ i b : ℕ, 8 ≤ i → i + b ≤ 2 * n → let z := 1 + i % 2; u i % (2 ^ b) = (Q * z) % (2 ^ b) ∧ 4 * Nat.dist (u i) (Q * z) < Q))
~~~

</details>

## bridge-random-rounding

**在不等容量下保单格均值并控制同行同列的联合舍入**　数学推导　[L-collatz-bridge-random-rounding](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-bridge-random-rounding)

给有限自然数集 I,J 和实矩阵 P,f，逐格 0≤fᵢⱼ≤Pᵢⱼ。证明存在有限个随机结果，各有正概率，总概率为 1。每个结果给一张矩阵 G，各格只取 0 或 Pᵢⱼ，且每格期望为 fᵢⱼ。每个结果中，任一行或列的总量相对 f 的绝对偏差至多该行或列的最大单格容量，空时取零。任意两个不同的同行格或同列格，其乘积期望至多各自期望的乘积。

<details><summary>English statement and starting points</summary>

Given finite sets I,J of natural numbers and real matrices P,f with 0≤fᵢⱼ≤Pᵢⱼ, prove the existence of a finite probability distribution with positive atom weights on matrices G. Each cell takes either 0 or Pᵢⱼ and has mean fᵢⱼ. In every outcome the absolute deviation of each row or column total from its total in f is at most its largest cell capacity, taken as zero for an empty line. For any two distinct cells in the same row or column, the expectation of their product is at most the product of their means.

Make the unsettled cells into a bipartite graph. Alternate increments along an even cycle or a path between leaves. Move to a boundary in each direction and choose probabilities so every increment has mean zero. Control products at a common endpoint and the total change after just one unsettled edge remains. Produce a finite distribution meeting all requirements or rule out every distribution for some input. This permits whole edge selection with at least one outcome preserving any chosen linear reward. Exact margins need not hold in every outcome.

</details>

**如何着手**　把尚未取整的格看成行列间的二分图。沿偶圈或两叶之间的路交替增减，向两边都试到触界，用概率使每格的平均变化为零。须跟踪同一端点上的乘积和失去最后一条未定边时的累计误差。交付同时满足各条件的有限分布，或排除某组容量下所有分布。这给定整边子表的取舍方法，任一线性奖励都有不低于原值的结果。它不保证每个结果都保留精确边缘。

**纸面推导**

从 f 开始，只画 0<Gᵢⱼ<Pᵢⱼ 的格，每格为连接对应行和列的一条边。若有圈取简单偶圈。否则在一棵非空树中取两叶间简单路，允许单边。沿圈或路交替标记 +1 和 −1，其余格标记 0。沿该方向和反向能前进的最大步长分别为 a,b，都是有限正数。以概率 b/(a+b)、a/(a+b) 选择增量 a、−b，再乘每格的标记加入当前表。至少一条边固定至边界，此后不改变。因未定格严格减少，整个分支树有限，无未定边时直接停止。

条件于当前表，每格增量均值为零。给定同行或同列的两格，若都变化，标记必相反，故增量乘积非正。展开乘积得其条件期望至多原乘积。沿有限树逐层取平均即得均值及乘积结论。

只要某个端点仍有两条或更多未定边，就不可能成为所选路的叶端，其总量保持不变。若直接从至少两条变成零条，最后一步也保持总量。第一次仅余一条未定边时，所有未来变动只在此格内进行，故最终相对初值的总误差至多该格的容量。初始已无或仅有一条时同理。因此每个结果都满足两端要求。任意实线性奖励在结果上的期望等于原奖励，至少有一个结果不会降低它。

应用到同报告表，设正行列概率为 pᵢ,qⱼ，同一报告 t 在两端的总概率均为 gₜ，Pᵢⱼ=pᵢqⱼ/gₜ，仅在同报告时可用。给定 0<λ≤1，成功格上有非负质量 F，行列和不超对应概率，且 λF≤P。记 aₜ 为报告 t 中最大的行或列原子权。按块把 F 缩成 fᵢⱼ=(λ−aₜ/gₜ)₊ Fᵢⱼ。对不成功格及缩至零的块，舍入的均值为零，故每个正概率结果都在这些地方为零。在其余块每格容量至多 (aₜ/gₜ)min(pᵢ,qⱼ)。故每个结果的行和至多 λpᵢ，列和至多 λqⱼ。记 Fₜ 为该块原成功质量，至少一个结果总量不低于 ∑ₜ(λ−aₜ/gₜ)₊ Fₜ≥λ∑ₜFₜ−∑ₜ aₜ，最后一步用了 Fₜ≤gₜ。同端乘积保障在这份概率分布上仍然成立。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (∀ (I J : Finset ℕ) (P f : ℕ → ℕ → ℝ), (∀ i ∈ I, ∀ j ∈ J, 0 ≤ f i j ∧ f i j ≤ P i j) → ∃ (S : Finset ℕ) (w : ℕ → ℝ) (g : ℕ → ℕ → ℕ → ℝ), (∀ t ∈ S, 0 < w t) ∧ (∑ t ∈ S, w t) = 1 ∧ (∀ t ∈ S, ∀ i ∈ I, ∀ j ∈ J, g t i j = 0 ∨ g t i j = P i j) ∧ (∀ i ∈ I, ∀ j ∈ J, (∑ t ∈ S, w t * g t i j) = f i j) ∧ (∀ t ∈ S, ∀ i ∈ I, ∀ a : ℝ, 0 ≤ a → (∀ j ∈ J, P i j ≤ a) → |(∑ j ∈ J, g t i j) - (∑ j ∈ J, f i j)| ≤ a) ∧ (∀ t ∈ S, ∀ j ∈ J, ∀ a : ℝ, 0 ≤ a → (∀ i ∈ I, P i j ≤ a) → |(∑ i ∈ I, g t i j) - (∑ i ∈ I, f i j)| ≤ a) ∧ (∀ i ∈ I, ∀ j ∈ J, ∀ k ∈ J, j ≠ k → (∑ t ∈ S, w t * g t i j * g t i k) ≤ f i j * f i k) ∧ (∀ j ∈ J, ∀ i ∈ I, ∀ k ∈ I, i ≠ k → (∑ t ∈ S, w t * g t i j * g t k j) ≤ f i j * f k j))
~~~

</details>

## bridge-deletion-budget

**同一批配对删去行列后两端二阶矩的分摊下界**　数学推导　[L-collatz-bridge-deletion-budget](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-bridge-deletion-budget)

取有限自然数集 I,J，各带严格正概率 pᵢ,qⱼ。报告 rᵢ,sⱼ 是同分布的非负整数，gₜ 是报告 t 的质量。置 Pᵢⱼ=pᵢqⱼ/gₜ 若 rᵢ=sⱼ=t，异报告时为零。给任意格集 E，令 B 在 E 上等于 P，别处为零。记 m 为 B 总和，V 为各行和的平方除以该行概率后累加，再加上各列的相应和。任意保留部分行列，删去行列的概率相加为 a。设 b 为保留子表的 B 总和，z 为保留子表中同报告且属于 E 的格的 pᵢqⱼ 之和，L 为不同报告数。证明 2b³≤Lz(V−(m−b)²/a)，其中 a=0 时分式取零。

<details><summary>English statement and starting points</summary>

Take finite sets I,J of natural numbers with strictly positive probabilities pᵢ,qⱼ. Reports rᵢ,sⱼ are nonnegative integers with the same distribution g. Set Pᵢⱼ=pᵢqⱼ/gₜ when rᵢ=sⱼ=t and zero otherwise. For a cell set E let B equal P on E and zero elsewhere. Let m be its total and let V sum squared row totals divided by row probabilities plus the analogous column sum. Keep arbitrary subsets of rows and columns. Let a sum the probabilities of deleted rows and columns. Let b be the total of B retained and z the sum of pᵢqⱼ over retained cells in E with equal reports. Let L count the distinct reports. Prove 2b³≤Lz(V−(m−b)²/a), interpreting the fraction as zero when a=0.

Split the second moments between deleted and retained endpoints. Use Cauchy on deleted totals, allowing cells deleted at both ends to be counted twice. For retained mass bound row and column squares within each report and then apply Hölder over reports. Cover empty and full retention and reports left on only one side, or exhibit a violating table. The lost mass and retained pairs share a second moment budget. This tests whether a proposed low cost scheme has enough raw pairs. It supplies no such pairs by itself.

</details>

**如何着手**　先把两端二阶矩按删去和保留分开。对删去的行列总和用 Cauchy 不等式，双删格可能重复计入。对保留质量则逐报告估计行列平方和，再对不同报告用 Hölder。交付须覆盖全删、全留和报告只剩一侧的情况，或给出违例概率表。该界让损失质量与保留配对共同使用同一份二阶矩，可检验给定小费用方案是否有足够的原始配对。上界本身不能保证存在这些配对。

**纸面推导**

设删去的行和列贡献的二阶矩为 V₀，保留端点上的原矩为 V₁。对所有删去端点累加 B 的整行和或整列和，结果至少 m−b，因为每个失去的格计一次或两次。对这个和用加权 Cauchy 得 (m−b)²≤aV₀，因而 V₁≤V−(m−b)²/a。若 a=0 则没有端点删除，该式按约定仍成立。

令 bₜ 为保留子表中报告 t 的 B 总量。保留的行在子表内的行和不超过其原行和。对报告 t 的这些行用加权 Cauchy，权和不超过 gₜ，故原行矩至少 bₜ²/gₜ。列同理，因而 2∑ₜbₜ²/gₜ≤V₁。这里报告取原表实际出现者，故 gₜ>0，即使保留表中该报告已经消失也可取 bₜ=0。另有 z=∑ₜgₜbₜ。将 bₜ 写成 (gₜbₜ)^(1/3)(bₜ²/gₜ)^(1/3)·1，用三因子 Hölder 得 b³≤z·(∑ₜbₜ²/gₜ)·L，合并即得。

由删除端点估计另得 b≥max(0,m−√(aV))，故不直接掌握 b 时也能代入较弱的 2 max(0,m−√(aV))³≤LzV。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (∀ (I J : Finset ℕ) (p q : ℕ → ℝ) (r s : ℕ → ℕ) (E : ℕ → ℕ → Prop), (∀ i ∈ I, 0 < p i) → (∀ j ∈ J, 0 < q j) → (∑ i ∈ I, p i) = 1 → (∑ j ∈ J, q j) = 1 → let g : ℕ → ℝ := fun t => ∑ i ∈ I, if r i = t then p i else 0; (∀ t : ℕ, g t = ∑ j ∈ J, if s j = t then q j else 0) → let P : ℕ → ℕ → ℝ := fun i j => if r i = s j then p i * q j / g (r i) else 0; let B : ℕ → ℕ → ℝ := fun i j => if E i j then P i j else 0; let m := ∑ i ∈ I, ∑ j ∈ J, B i j; let V := (∑ i ∈ I, (∑ j ∈ J, B i j) ^ 2 / p i) + (∑ j ∈ J, (∑ i ∈ I, B i j) ^ 2 / q j); ∀ U W : Finset ℕ, U ⊆ I → W ⊆ J → let a := (∑ i ∈ I \ U, p i) + (∑ j ∈ J \ W, q j); let b := ∑ i ∈ U, ∑ j ∈ W, B i j; let z := ∑ i ∈ U, ∑ j ∈ W, if E i j ∧ r i = s j then p i * q j else 0; let L := (I.image r).card; 2 * b ^ 3 ≤ (L : ℝ) * z * (V - (m - b) ^ 2 / a))
~~~

</details>

## bridge-residual-entropy

**保持两端边缘的子流补全与剩余质量熵界**　数学推导　[L-collatz-bridge-residual-entropy](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-bridge-residual-entropy)

取有限自然数集 I,J，各带严格正概率 pᵢ,qⱼ。报告 rᵢ,sⱼ 是同分布的非负整数，gₜ 是报告 t 的质量。置 Pᵢⱼ=pᵢqⱼ/gₜ 若 rᵢ=sⱼ=t，异报告时为零。对异报告处为零的非负表 A 记 D(A)=∑ᵢⱼAᵢⱼ ln(Aᵢⱼ/Pᵢⱼ)，零质量项取零。设此类表 f 的行列和分别不超过 pᵢ,qⱼ，w=1−∑ᵢⱼfᵢⱼ。证明存在同类表 Q 逐格不小于 f，边缘恰为 p,q，并且 D(Q)≤D(f)+w(1/4−ln w)。ln 为自然对数，w=0 时增量取零。

<details><summary>English statement and starting points</summary>

Take finite sets I,J of natural numbers with strictly positive probabilities pᵢ,qⱼ. Reports rᵢ,sⱼ are nonnegative integers with the same distribution g. Set Pᵢⱼ=pᵢqⱼ/gₜ when rᵢ=sⱼ=t and zero otherwise. For a nonnegative table A vanishing across different reports let D(A)=∑ᵢⱼAᵢⱼ ln(Aᵢⱼ/Pᵢⱼ), with zero mass terms set to zero. Suppose such a table f has row and column totals bounded by pᵢ and qⱼ respectively and set w=1−∑ᵢⱼfᵢⱼ. Prove that some table Q of the same kind dominates f cell by cell, has exact margins p,q and satisfies D(Q)≤D(f)+w(1/4−ln w). Use natural logarithms and zero increment at w=0.

Complete the remaining margins independently within each report. Keep both negative marginal terms when expanding the entropy of the added table. Merging the two masses costs a binary entropy per cell. Bound that entropy by concavity on rows and columns and average. Prove the stated bound that shrinks with residual mass or give a table for which every completion exceeds it. This turns partial success into resampling with exact margins at a quantified cost. Failure of one completion alone leaves the others to test.

</details>

**如何着手**　按报告将剩余的行列质量独立相乘补满。展开所加表的相对熵，保留行、列各自的负项。合并两份质量时的增量是按格计算的二元熵，可分别按行列求凹性上界再取平均。请证明随剩余量缩小的明确界，或给出任何补全都会超限的表。它让部分成功配对转成严格保边缘的重抽，同时量化补全费用。若某个补法超限，仍须检验其他补法。

**纸面推导**

在每个报告 t 内记原总质量为 gₜ，未用的行、列概率为 Rᵢ、Cⱼ，分别加总都等于同一个剩余量 wₜ。令 Gᵢⱼ=RᵢCⱼ/wₜ，在 wₜ=0 或异报告时取零。则 Q=f+G 具有所需边缘。下文使用自然对数，所有零质量的熵项取零。令 aᵢ=Rᵢ/pᵢ，bⱼ=Cⱼ/qⱼ，w=∑ₜwₜ。展开 G/P 得
D(G)=∑ᵢpᵢaᵢ ln aᵢ+∑ⱼqⱼbⱼ ln bⱼ−∑ₜwₜ ln(wₜ/gₜ)。
最后一项带负号后的值至多 −w ln w，由 x ln x 凸性及 ∑gₜ=1 得到。

记 H(x)=−x ln x−(1−x)ln(1−x)。混合增量 D(Q)−D(f)−D(G) 恰为 ∑Qᵢⱼ H(Gᵢⱼ/Qᵢⱼ)，忽略 Q 为零的格。对每一行应用 H 的凹性得其至多 ∑ᵢpᵢH(aᵢ)，对列也至多 ∑ⱼqⱼH(bⱼ)。取两个上界的平均并加回 D(G)，除去 −w ln w 的部分，至多为函数 φ(a)=a ln a−(1−a)ln(1−a) 的行列加权均值的平均。

对 0<a<1 令 t=1−a。由 ln a≤a−1 和 −ln t≤(1−t)/√t，得 φ(a)/a≤−t+√t≤1/4。后一对数界令 z=1/√t≥1，函数 z−1/z−2 ln z 从零起且导数为 (1−1/z)²。a=0,1 直接代入连续延拓。故两端平均至多 w/4，得到 D(Q)≤D(f)+w(1/4−ln w)。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (∀ (I J : Finset ℕ) (p q : ℕ → ℝ) (r s : ℕ → ℕ), (∀ i ∈ I, 0 < p i) → (∀ j ∈ J, 0 < q j) → (∑ i ∈ I, p i) = 1 → (∑ j ∈ J, q j) = 1 → let g : ℕ → ℝ := fun t => ∑ i ∈ I, if r i = t then p i else 0; (∀ t : ℕ, g t = ∑ j ∈ J, if s j = t then q j else 0) → let P : ℕ → ℕ → ℝ := fun i j => if r i = s j then p i * q j / g (r i) else 0; let K : (ℕ → ℕ → ℝ) → ℝ := fun G => ∑ i ∈ I, ∑ j ∈ J, G i j * Real.log (G i j / P i j); let F : (ℕ → ℕ → ℝ) → Prop := fun f => (∀ i ∈ I, ∀ j ∈ J, 0 ≤ f i j ∧ (r i ≠ s j → f i j = 0)) ∧ (∀ i ∈ I, (∑ j ∈ J, f i j) ≤ p i) ∧ (∀ j ∈ J, (∑ i ∈ I, f i j) ≤ q j); let C : (ℕ → ℕ → ℝ) → Prop := fun Q => (∀ i ∈ I, ∀ j ∈ J, 0 ≤ Q i j ∧ (r i ≠ s j → Q i j = 0)) ∧ (∀ i ∈ I, (∑ j ∈ J, Q i j) = p i) ∧ (∀ j ∈ J, (∑ i ∈ I, Q i j) = q j); ∀ f : ℕ → ℕ → ℝ, F f → let w : ℝ := 1 - ∑ i ∈ I, ∑ j ∈ J, f i j; ∃ Q : ℕ → ℕ → ℝ, C Q ∧ (∀ i ∈ I, ∀ j ∈ J, f i j ≤ Q i j) ∧ K Q ≤ K f + w * (1 / 4 - Real.log w))
~~~

</details>

## bridge-dyadic-lift

**分档配对费用与重抽信息量的逐表双向转换**　数学推导　[L-collatz-bridge-dyadic-lift](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-bridge-dyadic-lift)

取有限自然数集 I,J，各带严格正概率 pᵢ,qⱼ。报告 rᵢ,sⱼ 是同分布的非负整数，gₜ 是报告 t 的质量。置 Pᵢⱼ=pᵢqⱼ/gₜ 若 rᵢ=sⱼ=t，异报告时为零。各表非负且异报告处为零。给格集 E，0≤δ≤1，整数 N≥0 使同报告格均有 2ᴺPᵢⱼ≥1。设 f 限在 E 上，总质量 δ，行列和不超过 p,q。设 Q 边缘为 p,q，E 上质量至少 δ。令 B(f)=∑ᵢⱼ∑\_{0≤n&lt;N}max(fᵢⱼ−2ⁿPᵢⱼ,0)，D(Q)=∑ᵢⱼQᵢⱼlog₂(Qᵢⱼ/Pᵢⱼ)，零质量项取零。证明每个 f 可配一个逐格不小于它的 Q 满足 D(Q)≤B(f)+3/2。每个 Q 可配一个逐格不大于它的 f 满足 B(f)≤D(Q)+1/(e ln 2)，其中 e 为自然对数的底。

<details><summary>English statement and starting points</summary>

Take finite sets I,J of natural numbers with strictly positive probabilities pᵢ,qⱼ. Reports rᵢ,sⱼ are nonnegative integers with the same distribution g. Set Pᵢⱼ=pᵢqⱼ/gₜ when rᵢ=sⱼ=t and zero otherwise. Use nonnegative tables vanishing across different reports. Fix cells E, 0≤δ≤1 and an integer N≥0 with 2ᴺPᵢⱼ≥1 on every matching report cell. Let f be supported on E with mass δ and margins bounded by p,q. Let Q have exact margins p,q and mass at least δ on E. Set B(f)=∑ᵢⱼ∑\_{0≤n&lt;N}max(fᵢⱼ−2ⁿPᵢⱼ,0) and D(Q)=∑ᵢⱼQᵢⱼlog₂(Qᵢⱼ/Pᵢⱼ), using zero for zero mass terms. Prove each f admits such a Q dominating f cellwise with D(Q)≤B(f)+3/2. Each Q must admit such an f below Q cellwise with B(f)≤D(Q)+1/(e ln 2), with e the base of natural logarithms.

Locate the first power of two at least as large as each mass to reference ratio. The tiered charge differs from the positive logarithmic cost by at most the cell mass. Retain unused marginal entropy terms when completing and bound the negative log terms in reverse. Construct both tables including δ equal to zero or one, or rule out all matches for some input. Finite linear tiers can then approximate the information cost of a prescribed hit rate. Feasibility still depends on the actual pairs.

</details>

**如何着手**　每格先按质量与参考权之比，找首个不小于该比值的二幂。分档代价与正对数费用只差至多本格质量。补齐时需保留未用边缘的熵项，逆向则控制负对数部分。证明须给出两个方向的表且覆盖 δ 为零或一，反驳须排除某个输入的全部匹配表。这使固定命中率的信息费用可用有限个线性分档逼近。格集本身能否承载所给质量仍依赖真实配对。

**纸面推导**

先用二进位。记单格质量 a，参考权 p>0，x=a/p。若 x≤1，分档费和正部对数费都为零。若 x>1，令 k=⌈log₂x⌉≤N，因为 a≤1。单格分档费为 ka−(2ᵏ−1)p。减去 a log₂ x 后除以 a，得 t−2^t+1/x，其中 t=k−log₂x∈[0,1)。由凸性 2^t≤1+t，差值至少 −1。又 1/x≤2^(t−1) 且 t≤2^(t−1)，故差值至多 0。后一个比较可由 2^(t−1)−t 在 [0,1] 上递减且终值为零得到。异报告格没有质量，直接跳过。

先给定 Q，在 E 上按比例缩至总质量 δ 即得 f。δ=0 时直接取零。分档费随格质量单调，故 B(f)≤B(Q)≤Q 的正部对数费。每格自然对数费不小于 −Pᵢⱼ/e，全部 P 和为 1，故有逆向结论。

反向用 [bridge-residual-entropy](#bridge-residual-entropy) 补全 $f$。报告、参考表及行列容量相同，故可取 $Q\ge f$ 且自然对数费用至多增加 $w(1/4-\ln w)$，其中 $w=1-\delta$，零时取零。换回二进位后，原 f 费用至多 B(f)+δ。加上补全费用，令 w=1−δ，总额至多 B(f)+1+w(1/4−ln 2−ln w)/ln 2。最后的 w 项在 w=0 取零，在正半轴的最大值为 exp(−3/4)/(2 ln 2)，小于 1/2，因为 ln 2>1/2 而 exp(3/4)>1+3/4+(3/4)²/2>2。所得 Q 逐格不小于 f，故 E 质量达标。

### 从标签还原配对时的稳定性（bridge-lift-stability）

取有限自然数集 I,J，各带严格正概率 pᵢ,qⱼ。报告 rᵢ,sⱼ 是同分布的非负整数，gₜ 是报告 t 的质量。置 Pᵢⱼ=pᵢqⱼ/gₜ 若 rᵢ=sⱼ=t，异报告时为零。给非负表 Q，边缘为 p,q，异报告处为零。另给行列各自的非负整数标签，同侧同标签必同报告。设 uᵢ,vⱼ 为本行、本列各自标签的总概率，Wᵢⱼ 为 Q 在对应标签对上的总量，Rᵢⱼ=Wᵢⱼpᵢqⱼ/(uᵢvⱼ)。记 D(A)=∑ᵢⱼAᵢⱼ ln(Aᵢⱼ/Pᵢⱼ)，零质量项均取零。证明 R 也保两端边缘且异报告处为零，D(Q)−D(R)=∑ᵢⱼQᵢⱼ ln(Qᵢⱼ/Rᵢⱼ)，且 (∑ᵢⱼ|Qᵢⱼ−Rᵢⱼ|)²≤2(D(Q)−D(R))。ln 为自然对数。

每个标签对内，R 是对应 W 乘两端按标签条件化后的独立乘积。故该块总量仍为 W。对固定行 i，先在每个列标签内求和，得 W 乘 pᵢ/uᵢ，再跨列标签求和得 pᵢ。列同理。标签确定报告，故异报告的块原质量为零，R 也为零。

在正质量块上，R/P=Wgₜ/(uᵢvⱼ) 为常数，且 R 每格为正。将 ln(Q/P) 拆成 ln(Q/R)+ln(R/P)，只在 Q>0 的格上使用。第二项按块求和时可把权 Q 换成 R，因为块总量相同。于是得题中恒等式，且 D(R) 正是压缩表相对压缩参考表的费用。

取 E 为 Q>R 的格集，记 x=Q(E)，y=R(E)。由两表总和均为 1，绝对差之和为 2(x−y)。若 E 为空则两表相等，否则 0<y<x≤1。由 t ln t 的凸性，分别在 E 和补集上按 R 加权，得费用差至少 x ln(x/y)+(1−x)ln((1−x)/(1−y))。把右边看作 x 的函数，在 x=y 时值与一阶导数均为零，二阶导数 1/(x(1−x))≥4，故不小于 2(x−y)²，x=1 时取连续极限。于是距离平方至多两倍费用差。特别地，费用相同只可能 Q=R。

**应用。** 对真实命中格集 $E$，两张概率表的总量相同，所以 $|Q(E)-R(E)|\le\frac12\sum_{ij}|Q_{ij}-R_{ij}|$。若还原前后自然对数费用相差至多 $\eta$ 且 $Q(E)\ge\delta$，则 $R(E)\ge\delta-\sqrt{\eta/2}$。费用用二进对数时把根号内的 $\eta$ 换成 $\eta\ln2$。这里要先有给定的命中事件和原表，不能由标签一致本身推出真实命中。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (∀ (I J : Finset ℕ) (p q : ℕ → ℝ) (r s : ℕ → ℕ) (E : ℕ → ℕ → Prop), (∀ i ∈ I, 0 < p i) → (∀ j ∈ J, 0 < q j) → (∑ i ∈ I, p i) = 1 → (∑ j ∈ J, q j) = 1 → let g : ℕ → ℝ := fun t => ∑ i ∈ I, if r i = t then p i else 0; (∀ t : ℕ, g t = ∑ j ∈ J, if s j = t then q j else 0) → let P : ℕ → ℕ → ℝ := fun i j => if r i = s j then p i * q j / g (r i) else 0; let K : (ℕ → ℕ → ℝ) → ℝ := fun G => ∑ i ∈ I, ∑ j ∈ J, G i j * Real.log (G i j / P i j); let F : (ℕ → ℕ → ℝ) → Prop := fun f => (∀ i ∈ I, ∀ j ∈ J, 0 ≤ f i j ∧ (r i ≠ s j → f i j = 0)) ∧ (∀ i ∈ I, (∑ j ∈ J, f i j) ≤ p i) ∧ (∀ j ∈ J, (∑ i ∈ I, f i j) ≤ q j); let C : (ℕ → ℕ → ℝ) → Prop := fun Q => (∀ i ∈ I, ∀ j ∈ J, 0 ≤ Q i j ∧ (r i ≠ s j → Q i j = 0)) ∧ (∀ i ∈ I, (∑ j ∈ J, Q i j) = p i) ∧ (∀ j ∈ J, (∑ i ∈ I, Q i j) = q j); ∀ (N : ℕ) (δ : ℝ), 0 ≤ δ → δ ≤ 1 → (∀ i ∈ I, ∀ j ∈ J, r i = s j → 1 ≤ (2 : ℝ) ^ N * P i j) → let B : (ℕ → ℕ → ℝ) → ℝ := fun f => ∑ i ∈ I, ∑ j ∈ J, ∑ n ∈ Finset.range N, max (f i j - (2 : ℝ) ^ n * P i j) 0; let A : (ℕ → ℕ → ℝ) → Prop := fun f => F f ∧ (∀ i ∈ I, ∀ j ∈ J, ¬ E i j → f i j = 0) ∧ (∑ i ∈ I, ∑ j ∈ J, f i j) = δ; let H : (ℕ → ℕ → ℝ) → Prop := fun Q => C Q ∧ δ ≤ ∑ i ∈ I, ∑ j ∈ J, if E i j then Q i j else 0; (∀ f, A f → ∃ Q, H Q ∧ (∀ i ∈ I, ∀ j ∈ J, f i j ≤ Q i j) ∧ K Q / Real.log 2 ≤ B f + 3 / 2) ∧ (∀ Q, H Q → ∃ f, A f ∧ (∀ i ∈ I, ∀ j ∈ J, f i j ≤ Q i j) ∧ B f ≤ K Q / Real.log 2 + 1 / (Real.exp 1 * Real.log 2)))
~~~

</details>
