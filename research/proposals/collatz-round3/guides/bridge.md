# 由真实首达弧到周期点有界

[全辑索引](../README.md) · [开弧的错位、闭表的相位与重抽的代价](bridge_plus.md) · [同一末点上的多条首达弧](bridge_extra.md)

本页列出数学题面和研究提示。折叠的 Lean 部分是需要证明的命题类型。条件定理只证明显式前提下的结论。

- [低带取整与起点余类唯一恢复开弧](#bridge-arc-decoder)　等价定理
- [从同一批真边的两端二阶矩构造低费用重抽](#bridge-edge-coupling)　数学推导
- [同一末点的全部非闭合开弧能积累多少权](#bridge-tail-sieve)　数学推导
- [开弧总权的固定门槛恰好识别 F₃](#bridge-mass-cutoff)　等价定理
- [每个奇步预算下任意指定错位的二进余类](#bridge-arc-family)　数学推导

快捷映射 $T$ 在偶数上减半，在奇数上取 $(3x+1)/2$，第零项取起点。F₃ 表示全体正周期点有共同上界。取 $h\ge3$，$h\equiv3\pmod4$。下称记录为奇数 $h<x<2h$ 连同正整数 $n$，满足 $x_i=T^ix$ 在 $i<n$ 时均大于 $h$ 且 $x_n=h$。令 $K$ 数从起点至末点的奇数，$V=T(h)$，$J=(V-x)/2$。有 $J=0$ 才闭合。总权判据并不先筛掉非闭合弧。

解码和尾界给出总权判据的两面估计。把固定门槛改成一致趋零后，所有固定错位均需处理。另有一条可独立使用的有限表构造，适于把原圈上精确命中的配对计数转为保持边缘的重抽。它不假定真实配对足够多。

## bridge-arc-decoder

**低带取整与起点余类唯一恢复开弧**　等价定理　[L-collatz-bridge-arc-decoder](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-bridge-arc-decoder)

快捷步 T 偶时折半，奇时取 (3x+1)/2。对 h≥3 且 h≡3 模 4，取奇数 h&lt;x&lt;2h。令 xᵢ=Tⁱx，若 xₙ=h 且此前都大于 h，就记下 (x,n)，n≥1。对整数 1≤b≤h，令 K 数 x₀ 至 xₙ 的奇项，I 为对这些奇项 u 求 ⌊8Kh/(3bu)⌋ 的总和，F=K ln3+bI/(8Kh)。候选奇数 h&lt;y&lt;2h 满足 y≡x 模 b，若 b&gt;1 还要求 x,y 同处 3h/2 的一侧。证明对每个非负整数 A，|F−A ln2−ln((3h+1)/(2y))|≤b/(8h) 当且仅当 y=x 且 A=n+1。

<details><summary>English statement and starting points</summary>

Let T halve evens and send odd x to (3x+1)/2. For h≥3 congruent to 3 modulo 4, take odd h&lt;x&lt;2h. Write xᵢ=Tⁱx. Record (x,n) for n≥1 when xₙ=h and xᵢ&gt;h for every i&lt;n. For an integer 1≤b≤h, let K count odd terms from x₀ through xₙ, sum ⌊8Kh/(3bu)⌋ over those terms u to get I, and put F=K ln3+bI/(8Kh). Take any odd h&lt;y&lt;2h with y≡x modulo b. If b&gt;1 require x and y to lie on the same side of 3h/2. Prove for every nonnegative integer A that |F−A ln2−ln((3h+1)/(2y))|≤b/(8h) exactly when y=x and A=n+1.

Start with the step product including h as an odd input. First arrival rules out repetitions, allowing a sum over distinct reciprocal squares. Rounding and linearization give errors of opposite signs. The paper argument must work for every candidate, including near doubling when b=1. Supply a full proof or an actual admissible counterexample. This recovers the entrance for a cycle test. Ambiguity in a permuted table would concern a relaxation.

</details>

**如何着手**　从逐步乘积入手，连末点 h 的奇输入也算一次。先用首达条件排除重复，再对互异整数的平方倒数求和。取整与线性化产生方向相反的误差。导读给出的纸证要对所有候选同时有效，尤其要处理 b=1 时贴近两倍边界的候选。交付可为全参数证明或满足完整条件的反例。结论可恢复回圈试验的真实入口，乱排读数造成的歧义不推翻命题。

**纸面推导**

记 $V=(3h+1)/2$，$I_b$ 为题中的取整和。若 $x_i=x_j$ 且 $i<j\le n$，再走 $n-j$ 步就在 $n$ 之前达到 $h$，矛盾。令
$$
c=\sum_{u\ {\rm 奇}}\ln(1+1/(3u)),\qquad L=\sum_{u\ {\rm 奇}}1/(3u).
$$
求和从 $x_0$ 到 $x_n$，包括两端。由 $0\le t-\ln(1+t)\le t^2/2$ 和 $u^{-2}\le 1/(u-1)-1/u$，
$$
0\le L-c\le\frac1{18(h-1)}\le\frac1{12h},\qquad
0\le L-\frac{bI_b}{8Kh}<\frac b{8h}.
$$
故 $|bI_b/(8Kh)-c|<b/(8h)$。每个偶步的倍率为 $1/2$，每个奇步的倍率为 $3(1+1/(3u))/2$。连乘到 $V$ 得
$$
K\ln3+c-(n+1)\ln2=\ln(V/x).
$$
这已验证真候选。任何通过的候选都满足
$|\ln(y/x)+(n+1-A)\ln2|<b/(4h)$。
若 $A\ne n+1$，左侧至少是 $\ln(2\min(x,y)/\max(x,y))$。当 $b>1$，同半区给比值 $\max/\min\le3/2$，故下界 $\ln(4/3)>1/4$。当 $b=1$，用 $\min\ge h+1,\max\le2h-1$，下界至少 $\ln((2h+2)/(2h-1))\ge3/(2h+2)>1/(4h)$。均不可能。此时 $A=n+1$，若 $x\ne y$，同余给 $|x-y|\ge b$，所以 $|\ln(y/x)|\ge b/(2h)$，仍矛盾。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let Arc : ℕ → ℕ → ℕ → Prop := fun h x n => h < x ∧ x < 2 * h ∧ x % 2 = 1 ∧ 0 < n ∧ X n x = h ∧ ∀ i < n, h < X i x; let O : ℕ → ℕ → Finset ℕ := fun x n => (Finset.range (n + 1)).filter (fun i => X i x % 2 = 1); let F : ℕ → ℕ → ℕ → ℕ → ℝ := fun h x n b => let k := (O x n).card; let q := ∑ i ∈ O x n, (8 * k * h) / (3 * b * X i x); (k : ℝ) * Real.log 3 + (b : ℝ) * (q : ℝ) / (8 * (k : ℝ) * (h : ℝ)); ∀ h x n b : ℕ, 3 ≤ h → h % 4 = 3 → Arc h x n → 0 < b → b ≤ h → ∀ y A : ℕ, h < y → y < 2 * h → y % 2 = 1 → y % b = x % b → (1 < b → (2 * y < 3 * h ↔ 2 * x < 3 * h)) → (|F h x n b - (A : ℝ) * Real.log 2 - Real.log ((3 * (h : ℝ) + 1) / (2 * (y : ℝ)))| ≤ (b : ℝ) / (8 * (h : ℝ)) ↔ (y = x ∧ A = n + 1)))
~~~

</details>

## bridge-edge-coupling

**从同一批真边的两端二阶矩构造低费用重抽**　数学推导　[L-collatz-bridge-edge-coupling](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-bridge-edge-coupling)

两张有限自然数表 I,J 分别有严格正的概率 p,q。报告 r(i),s(j) 取非负整数且同分布 g。相同报告 t 的参考权 Pᵢⱼ=pᵢqⱼ/g(t)，其余为零。任给边集 E，令 m&gt;0 为其参考质量，dᵢ,eⱼ 为给定行或列的条件命中率，V=∑pᵢdᵢ²+∑qⱼeⱼ²。证明存在非负联合表 Q 保持 p,q，逐格 mQ≤2P，E 外另有 2Q≤3P，且 E 上总质量至少 m²/(2(m²+V))。

<details><summary>English statement and starting points</summary>

Let I and J be finite sets of nonnegative integers with strictly positive probability weights p and q. Reports r(i) and s(j) are nonnegative integers with the same law g. Set Pᵢⱼ=pᵢqⱼ/g(t) for equal reports t and zero otherwise. For any edge set E of positive P mass m, let dᵢ and eⱼ be its row and column conditional hit rates and V=∑pᵢdᵢ²+∑qⱼeⱼ². Prove there is a nonnegative joint table Q with the same marginals, mQ≤2P throughout, 2Q≤3P off E, and mass at least m²/(2(m²+V)) on E.

For cycle applications let the vertices be real pairs of dates, resampled independently within a report, and retain only exact hits. Divide each hit weight by m+dᵢ+eⱼ, bound both marginals, then center within the report in both coordinates. The paper proof controls hits and failures on the same table. Supply a general construction or admissible data violating the assertion. Bounds on m and V for actual integers remain separate. Row and column estimates from different edge sets do not suffice.

</details>

**如何着手**　在回圈实验里，可把行列取成真实日对，按共同报告独立重抽，边只收精确命中。先把每条命中边原权除以 m+dᵢ+eⱼ，检验行列都不超载，再在报告内扣掉两份边缘并加回平均值。导读纸证把命中率和失败费用放在同一张表上。交付全参数构造或违反结论的合格表。即使完成，也仍须从整数关系估出 m,V。分别在两批边上控制行列不足。

**纸面推导**

记 $B=P1_E$，原权 $P$ 的两张边缘为 $p,q$。令
$$
f_{ij}=B_{ij}/(m+d_i+e_j),\qquad
u_i=\sum_j f_{ij}/p_i,\quad v_j=\sum_i f_{ij}/q_j .
$$
若 $d_i>0$，该行总和至多 $\sum_j B_{ij}/d_i=p_i$。若为零则整行零。列同理，因此 $u_i,v_j\in[0,1]$。由加权 Cauchy，
$$
m^2\le(\sum f_{ij})\sum B_{ij}(m+d_i+e_j)
=(\sum f_{ij})(m^2+V).
$$
每个正质量报告 $t$ 取 $c_t$ 为同报告块的 $f$ 总和除以 $g(t)$，故 $0\le c_t\le1$。对同报告格设
$$
Q_{ij}=P_{ij}\big(1+(c_t-u_i-v_j)/2\big)+f_{ij}/2,
$$
其余格令零。$P$ 在行 $i$ 上对 $v_j$ 的条件均值为 $c_t$，在列 $j$ 上对 $u_i$ 亦然，故两边缘都保持。括号介于零与 $3/2$。从 $Q\ge f/2$ 得成功下界，失败格 $f=0$，全表由 $f\le P/m$ 和 $m\le1$ 得 $mQ\le2P$。无正质量的报告无需计算。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (∀ (I J : Finset ℕ) (p q : ℕ → ℝ) (r s : ℕ → ℕ) (E : ℕ → ℕ → Prop), (∀ i ∈ I, 0 < p i) → (∀ j ∈ J, 0 < q j) → (∑ i ∈ I, p i) = 1 → (∑ j ∈ J, q j) = 1 → let g : ℕ → ℝ := fun t => ∑ i ∈ I, if r i = t then p i else 0; (∀ t : ℕ, g t = ∑ j ∈ J, if s j = t then q j else 0) → let P : ℕ → ℕ → ℝ := fun i j => if r i = s j then p i * q j / g (r i) else 0; let B : ℕ → ℕ → ℝ := fun i j => if E i j then P i j else 0; let d : ℕ → ℝ := fun i => (∑ j ∈ J, B i j) / p i; let e : ℕ → ℝ := fun j => (∑ i ∈ I, B i j) / q j; let m := ∑ i ∈ I, ∑ j ∈ J, B i j; let V := (∑ i ∈ I, p i * (d i) ^ 2) + (∑ j ∈ J, q j * (e j) ^ 2); 0 < m → ∃ Q : ℕ → ℕ → ℝ, (∀ i ∈ I, (∑ j ∈ J, Q i j) = p i) ∧ (∀ j ∈ J, (∑ i ∈ I, Q i j) = q j) ∧ (∀ i ∈ I, ∀ j ∈ J, 0 ≤ Q i j ∧ m * Q i j ≤ 2 * P i j ∧ (¬ E i j → 2 * Q i j ≤ 3 * P i j)) ∧ m ^ 2 ≤ 2 * (m ^ 2 + V) * (∑ i ∈ I, ∑ j ∈ J, if E i j then Q i j else 0))
~~~

</details>

## bridge-tail-sieve

**同一末点的全部非闭合开弧能积累多少权**　数学推导　[L-collatz-bridge-tail-sieve](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-bridge-tail-sieve)

快捷步 T 偶时折半，奇时取 (3x+1)/2。对 h≥3 且 h≡3 模 4，取奇数 h&lt;x&lt;2h。令 xᵢ=Tⁱx，若 xₙ=h 且此前都大于 h，就记下 (x,n)，n≥1。取 n≤t 的全部记录。记 K 为 x₀ 到 xₙ 中奇数个数，I 为对这些奇数 y 求 ⌊8Kh/(3y)⌋ 的总和。给定非负整数值函数 a，设 Z=h(K ln3+I/(8Kh)−a(x) ln2)，权为 1/(1+16Z²)。证明对所有非负整数 t,R 和所有 a，满足 |3h+1−2x|&gt;4R 的记录总权不超过 16/(49(R+1))。

<details><summary>English statement and starting points</summary>

Let T halve evens and send odd x to (3x+1)/2. For h≥3 congruent to 3 modulo 4, take odd h&lt;x&lt;2h. Write xᵢ=Tⁱx. Record (x,n) for n≥1 when xₙ=h and xᵢ&gt;h for every i&lt;n. Use all records with n≤t. Count odd entries from x₀ through xₙ as K and sum ⌊8Kh/(3y)⌋ over these odd entries y to get I. For any map a from nonnegative integers to nonnegative integers put Z=h(K ln3+I/(8Kh)−a(x) ln2) and assign weight 1/(1+16Z²). Prove for all nonnegative integers t,R and all a that the records with |3h+1−2x|&gt;4R have total weight at most 16/(49(R+1)).

Use the open arc product, separating a(x) different from n+1. Group by the integer |3h+1−2x|/4. Each level has at most two starts with unique first arrivals. Prove the uniform estimate in the guide or exhibit a violating table at one h. At R=0 this prevents false cycle signals accumulated from many open arcs. Testing fixed horizons leaves longer first arrivals uncontrolled.

</details>

**如何着手**　从开弧解码的乘积式出发，先单独处理 a(x) 不等于 n+1 的情形，再按 |3h+1−2x|/4 的整数层求和。每层最多有两个不同起点，每个起点的首达时间唯一。交付导读中一致尾界的完整证明，或给出同一 h 的合格反例表。R=0 的结论可阻止大量非闭合弧误触周期门槛。固定 t 的计算不足以控制任意长的首达。

**纸面推导**

沿用解码题的连乘和误差推导，取 $b=1$。置 $V=(3h+1)/2,\ j=|V-x|/2$。两数同为奇数，$j$ 是非负整数且 $j\le h/4$，因为 $h+1\le x\le2h-1$。若 $a(x)=n+1$，则
$h|\ln(V/x)|\ge h|V-x|/\max(V,x)\ge j$。
若 $a(x)\ne n+1$，对数主项的绝对值至少为
$\min(\ln(2x/V),\ln(2V/x))\ge\ln(4/3)>1/4$。
故在 $j\ge1$ 时均有 $|Z|\ge j-1/8\ge7j/8$，单项权至多 $4/(49j^2)$。每个 $j$ 至多两种 $x$，每个 $x$ 首达时间唯一。求和时第 $R+1$ 项单列，其后用 $1/j^2\le1/(j-1)-1/j$，故总权至多
$\frac8{49}((R+1)^{-2}+(R+1)^{-1})\le16/(49(R+1))$。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let Arc : ℕ → ℕ → ℕ → Prop := fun h x n => h < x ∧ x < 2 * h ∧ x % 2 = 1 ∧ 0 < n ∧ X n x = h ∧ ∀ i < n, h < X i x; let O : ℕ → ℕ → Finset ℕ := fun x n => (Finset.range (n + 1)).filter (fun i => X i x % 2 = 1); let F : ℕ → ℕ → ℕ → ℕ → ℝ := fun h x n b => let k := (O x n).card; let q := ∑ i ∈ O x n, (8 * k * h) / (3 * b * X i x); (k : ℝ) * Real.log 3 + (b : ℝ) * (q : ℝ) / (8 * (k : ℝ) * (h : ℝ)); let S : ℕ → ℕ → Finset (ℕ × ℕ) := fun h t => ((Finset.Ioo h (2 * h)).product (Finset.Icc 1 t)).filter (fun z => Arc h z.1 z.2); let W : ℕ → (ℕ → ℕ) → ℕ × ℕ → ℝ := fun h a z => 1 / (1 + 16 * ((h : ℝ) * (F h z.1 z.2 1 - (a z.1 : ℝ) * Real.log 2)) ^ 2); ∀ h t R : ℕ, 3 ≤ h → h % 4 = 3 → ∀ a : ℕ → ℕ, let B := (S h t).filter (fun z => 4 * R < Nat.dist (3 * h + 1) (2 * z.1)); 49 * ((R : ℝ) + 1) * (∑ z ∈ B, W h a z) ≤ 16)
~~~

</details>

## bridge-mass-cutoff

**开弧总权的固定门槛恰好识别 F₃**　等价定理　[L-collatz-bridge-mass-cutoff](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-bridge-mass-cutoff)

快捷步 T 偶时折半，奇时取 (3x+1)/2。对 h≥3 且 h≡3 模 4，取奇数 h&lt;x&lt;2h。令 xᵢ=Tⁱx，若 xₙ=h 且此前都大于 h，就记下 (x,n)，n≥1。取 n≤t 的全部记录。记 K 为 x₀ 到 xₙ 中奇数个数，I 为对这些奇数 y 求 ⌊8Kh/(3y)⌋ 的总和。给定非负整数值函数 a，设 Z=h(K ln3+I/(8Kh)−a(x) ln2)，权为 1/(1+16Z²)。证明所有正周期点有统一上界，当且仅当存在自然数 H，使所有上述 h≥H、非负整数 t 和函数 a 的记录总权均不超过 1/2。正周期点指经某个正步数回到自身的正整数。

<details><summary>English statement and starting points</summary>

Let T halve evens and send odd x to (3x+1)/2. For h≥3 congruent to 3 modulo 4, take odd h&lt;x&lt;2h. Write xᵢ=Tⁱx. Record (x,n) for n≥1 when xₙ=h and xᵢ&gt;h for every i&lt;n. Use all records with n≤t. Count odd entries from x₀ through xₙ as K and sum ⌊8Kh/(3y)⌋ over these odd entries y to get I. For any map a from nonnegative integers to nonnegative integers put Z=h(K ln3+I/(8Kh)−a(x) ln2) and assign weight 1/(1+16Z²). Prove that positive integers returning to themselves in some positive time are uniformly bounded if and only if there exists a natural number H such that for every such h≥H, nonnegative t and function a the total weight is at most 1/2.

Cut a minimal period at its smallest state h and check that the successor first reaches h at the end of the cut arc. Choose the correct shift for a closed arc. For the converse use the uniform tail estimate from the guide. Prove both directions including the passage from finitely many minima to bounded peaks, or rigorously refute the equivalence. A bounded scan cannot establish the eventual inequality.

</details>

**如何着手**　先在最小正周期上选最小点 h，检查从其后继出发到 h 是首达。闭合时取正确的整数移位取得一项大权，反向对非零错位调用导读中的统一尾界。完整交付要处理有限个低末点如何控制最高周期点，也可用严格反例否定等价式。该题只建立判据，不能把有限表通过当作充分大 h 上一致通过。

**纸面推导**

若所有正周期点至多为 $M$，取 $H=M+1$。任何记录若 $x=V=(3h+1)/2$，则 $h$ 经 $n+1$ 步回返，矛盾。故尾界题的 $R=0$ 给总权至多 $16/49<1/2$。
反向考虑任意正整数圈，取最短周期上的最低点 $h\ge\max(H,3)$。它不能是偶数。若 $h\equiv1\bmod4$，第二步为 $(3h+1)/4<h$，也不可能。故 $h\equiv3\bmod4$，其后继 $x=V$ 是介于 $h,2h$ 的奇数。从 $x$ 走到 $h$ 的首次回访给合格记录 $(x,n)$。取 $t=n$ 且 $a$ 恒等于 $n+1$，解码题的误差式给 $|Z|<1/8$，故此项权大于 $4/5$，矛盾。所有圈的最低点因而只取有限多个值。每个最低点的未来由映射唯一决定，若周期性则仅访问有限多个点，其有限并即给全体正周期点的统一上界。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let Arc : ℕ → ℕ → ℕ → Prop := fun h x n => h < x ∧ x < 2 * h ∧ x % 2 = 1 ∧ 0 < n ∧ X n x = h ∧ ∀ i < n, h < X i x; let O : ℕ → ℕ → Finset ℕ := fun x n => (Finset.range (n + 1)).filter (fun i => X i x % 2 = 1); let F : ℕ → ℕ → ℕ → ℕ → ℝ := fun h x n b => let k := (O x n).card; let q := ∑ i ∈ O x n, (8 * k * h) / (3 * b * X i x); (k : ℝ) * Real.log 3 + (b : ℝ) * (q : ℝ) / (8 * (k : ℝ) * (h : ℝ)); let S : ℕ → ℕ → Finset (ℕ × ℕ) := fun h t => ((Finset.Ioo h (2 * h)).product (Finset.Icc 1 t)).filter (fun z => Arc h z.1 z.2); let W : ℕ → (ℕ → ℕ) → ℕ × ℕ → ℝ := fun h a z => 1 / (1 + 16 * ((h : ℝ) * (F h z.1 z.2 1 - (a z.1 : ℝ) * Real.log 2)) ^ 2); ((∃ M : ℕ, ∀ x k : ℕ, 1 ≤ x → 0 < k → X k x = x → x ≤ M) ↔ (∃ H : ℕ, ∀ h : ℕ, H ≤ h → 3 ≤ h → h % 4 = 3 → ∀ (t : ℕ) (a : ℕ → ℕ), (∑ z ∈ S h t, W h a z) ≤ 1 / 2)))
~~~

</details>

## bridge-arc-family

**每个奇步预算下任意指定错位的二进余类**　数学推导　[L-collatz-bridge-arc-family](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-bridge-arc-family)

快捷步 T 偶时折半，奇时取 (3x+1)/2。对 h≥3 且 h≡3 模 4，取奇数 h&lt;x&lt;2h。令 xᵢ=Tⁱx，若 xₙ=h 且此前都大于 h，就记下 (x,n)，n≥1。记 K 为 x₀ 至 xₙ 中奇数的个数，V=(3h+1)/2，J=(V−x)/2。证明对任意整数 k≥1 和非负整数 L,b,r，都存在一条记录使 K=k+1，h&gt;L，|J|&gt;L 且 J≡r 模 2ᵇ。位数 b 与奇步预算 k 可独立指定，J 允许为负。

<details><summary>English statement and starting points</summary>

Let T halve evens and send odd x to (3x+1)/2. For h≥3 congruent to 3 modulo 4, take odd h&lt;x&lt;2h. Write xᵢ=Tⁱx. Record (x,n) for n≥1 when xₙ=h and xᵢ&gt;h for every i&lt;n. Let K count the odd entries from x₀ through xₙ, V=(3h+1)/2 and J=(V−x)/2. Prove that for every integer k≥1 and nonnegative integers L,b,r there is a record with K=k+1, h&gt;L, |J|&gt;L and J congruent to r modulo 2ᵇ. The bit count b is independent of k. Negative offsets are allowed.

Put a factor 2ᵏ into x+1 for k odd steps, then choose q halvings so that x/2&lt;h&lt;x. Multiply the offset equation by 2^(q+2). Check that the coefficient of the odd factor is odd and that the same congruence forces integral h congruent to 3 modulo 4. Construct all cases or rule out a parameter choice. This tests arbitrarily long bit filters while leaving fixed small offsets unresolved.

</details>

**如何着手**　令 x+1 含有因子 2ᵏ，先连续做 k 次奇步，再选折半次数 q 使 h 落在 x/2 与 x 之间。将错位等式乘以 2^(q+2)，检查奇因子的系数为奇数，并验证同一同余式能保证 h 是整数且模 4 余 3。交付全参数构造或严格排除某组参数。这检验任意多位的筛选能力，未给固定小错位的无界首达列。

**纸面推导**

取最小的严格大于 $3^k$ 的二幂 $2^{k+q}$，有 $q\ge1$ 且 $2^{k+q}<2\cdot3^k$。设 $C=3^{k+1}-2^{k+q+1}$，选取趋向无穷的正整数 $t$ 满足
$$
 Ct+3(2^q-1)\equiv2^{q+2}r\pmod {2^{q+b+2}}.
$$
$C$ 为奇数，因此解是一整个余类，模 2 可知 $t$ 为奇数。模 $2^q$ 给 $3(3^kt-1)\equiv0$，故 $h=(3^kt-1)/2^q$ 为整数。置 $x=2^kt-1$，则
$$
 2^q(3h+1-2x)=Ct+3(2^q-1).
$$
约去 $2^q$ 得 $3h+1-2x\equiv4r\bmod 2^{b+2}$。因 $x$ 奇，模 4 有 $3h\equiv1$，即 $h\equiv3$。再除以 4 即得到带符号的 $J$ 满足题设。

$x/h\to 2^{k+q}/3^k\in(1,2)$，又 $C\ne0$，故可同时取 $h\ge3,\ h>L,\ |J|>L,\ h<x<2h$。前段 $x_i=3^i2^{k-i}t-1$，$0\le i\le k$，严格增加，前 $k$ 次输入为奇，$x_k=2^qh$。再折半 $q$ 次恰好到 $h$，此前均在其上。故 $n=k+q$，含末点奇数个数为 $k+1$。

**指定错位方向。** 给定 $B\ge0,\varepsilon>0$，取足够大的 $K$ 和正整数 $a$，使 $s=K\ln3-a\ln2$ 取指定符号且 $0<2|s|<\min(\varepsilon,\ln(4/3))$。这由 $\ln3/\ln2$ 无理和圆周稠密性得到。取 $k=K-1,b=B,r=0$，让 $L\ge B$ 足够大，使奇数项对数修正 $0<c\le K/(3h)<|s|$。因 $3/4<V/x<3/2$，若 $n+1\ne a$，则 $s+c=\ln(V/x)+(n+1-a)\ln2$ 的绝对值至少为 $\ln(4/3)$，矛盾。于是 $s+c=\ln(V/x)$，错位 $J$ 与 $s$ 同号，且 $x\equiv V\bmod 2^B$。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let Arc : ℕ → ℕ → ℕ → Prop := fun h x n => h < x ∧ x < 2 * h ∧ x % 2 = 1 ∧ 0 < n ∧ X n x = h ∧ ∀ i < n, h < X i x; let O : ℕ → ℕ → Finset ℕ := fun x n => (Finset.range (n + 1)).filter (fun i => X i x % 2 = 1); ∀ k L b r : ℕ, 0 < k → ∃ h x n : ℕ, 3 ≤ h ∧ L < h ∧ h % 4 = 3 ∧ Arc h x n ∧ (O x n).card = k + 1 ∧ (3 * h + 1) % (2 ^ (b + 2)) = (2 * x + 4 * r) % (2 ^ (b + 2)) ∧ 4 * L < Nat.dist (3 * h + 1) (2 * x))
~~~

</details>
