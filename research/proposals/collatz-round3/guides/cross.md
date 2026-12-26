# 短带、开弧与周期点

[全辑索引](../README.md)

本页列出数学题面和研究提示。折叠的 Lean 部分是需要证明的命题类型。条件定理只证明显式前提下的结论。

- [以一个半区间夹住全部允许的最低端点](#cross-envelope)　数学推导
- [双侧整数筛选的临界指数与时长截断](#cross-powers)　条件等价定理
- [一次有限截断直接控制所有正周期点](#cross-periodic)　条件定理
- [同一截断同时控制双端低弧的峰和缩首违例](#cross-transfers)　条件定理
- [两侧筛选排除全部固定错位的高位重现](#cross-shifts)　条件定理

先读 cross-envelope。只看一次固定长度时，它把小分母证书允许的最低端点夹在两个相差 n 的整数之间。加上来自另一侧二幂的 U，便能同时容纳两种符号的时钟差。cross-periodic 只用长度截断，另外两条推论把同一输入用于没有回程的真弧。

正整数上 T 把偶数减半，把奇数 x 送到 (3x+1)/2。对正整数 b，记 A(b) 为使 2ᵃ>3ᵇ 的最小自然数 a，J(b)=⌊b·3ᵇ/(2^A(b)−3ᵇ)⌋。令 K(n) 为 n<b≤2n 时 J(b) 的最大值。令 U(b)=⌊b·3ᵇ/(3ᵇ−2^(A(b)−1))⌋，R(n) 为 K(n)+n 与全部 1≤b≤2n 的 U(b) 中的最大值。从正数 x 走 n≥1 步，记两端较小者为 m、较大者为 M。若含两端的 n+1 项互异，均不低于 m，M≤2m 且 m≤R(n)，称此段入选。 步数始终按快捷映射计。K(n) 不预设单调性。筛选含非周期的开放轨道段。

## 一个数值选择

在 [Bouchelaghem、He、Li、Wu，J. Korean Math. Soc. 61 (2024), 293–307，特别是第 4 表](https://pdf.medrang.co.kr/JKMS/2024/061/JKMS-61-2-293-307.html) 中，令 $a=3$，所用一对对数是 $\ln(2/3),\ln(4/3)$，表内同时线性无关测度的数值为 4.125。整数基变换的行列式是 1。具体地，
$$a\ln2-b\ln3=(2b-a)\ln(2/3)+(a-b)\ln(4/3).$$
若左侧绝对值小于 1，则 $a=O(b)$。因此可把高度换成 $b$，在表列数值之上留出余量，例如采用 $62/15=4.1333\ldots$。对小高度的有限个非零差缩小常数，差至少 1 的情形直接满足。这给出某个自然数 $D\ge1$ 使 $D b^{62}|a\ln 2-b\ln3|^{15}\ge 1$，没有给出具体 $D$。用 $p=36,q=7$ 时 $pv-q(u+v)=1$，故双侧筛子只需统一的 $n^{36}\le C M^7$。该轨道估计尚未证明。更早的 [Lagarias 与 Soundararajan 引理 5.3 证明中的式 (5.11)](https://arxiv.org/pdf/math/0509175#page=13) 引用 Rhin 的 7.616，也足以支持更强的轨道前提如 $n^{10}\le C M$。

## cross-envelope

**以一个半区间夹住全部允许的最低端点**　数学推导　[L-collatz-cross-envelope](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-cross-envelope)

对正整数 b，记 A(b) 为使 2ᵃ&gt;3ᵇ 的最小自然数 a，J(b)=⌊b·3ᵇ/(2^A(b)−3ᵇ)⌋。令 K(n) 为 n&lt;b≤2n 时 J(b) 的最大值。给定正整数 n,m，若有自然数 a,b 满足 1≤b≤2n、3ᵇ&lt;2ᵃ、2ᵃmᵇ≤3ᵇ(m+1)ᵇ，就称 m 合格。证明 K(n)≥2n，所有 m≤K(n) 都合格，任何合格 m 都不超过 K(n)+n。

<details><summary>English statement and starting points</summary>

For b≥1 put A(b)=1+⌊log₂(3ᵇ)⌋ and J(b)=⌊b·3ᵇ/(2^A(b)−3ᵇ)⌋. Let K(n) be the maximum of J(b) for n&lt;b≤2n. For integers n,m≥1 call m admissible if there are natural a,b with 1≤b≤2n, 3ᵇ&lt;2ᵃ and 2ᵃmᵇ≤3ᵇ(m+1)ᵇ. Prove K(n)≥2n, every m≤K(n) is admissible, and every admissible m satisfies m≤K(n)+n.

Scale a witness into (n,2n] in its denominator and lower its numerator to the first available one. For the lower inclusion take the linear binomial term. For the converse compare consecutive binomial coefficients from the quadratic term on. At n=1, K=2 and m=3 is admissible. A successful bound leaves at most n undecided integers and gives a finite range for each orbit length.

</details>

**如何着手**　先把证书的分母乘到 (n,2n]，再把分子降到最低可用值。下界只需二项式首项。反向从第二项起，比较相邻项系数，目标是把不确定区间缩至 n 个整数。n=1 时 K=2，m=3 合格，不能无故删去余量。这个筛选让逐长度的真轨道检验有明确有限范围。

**纸面推导**

记 $d_b=2^{A(b)}/3^b-1$，则 $0<d_b<1$，因为 $3^b$ 是大于 1 的奇数。取 $b=2n$ 即有 $K(n)\ge2n$。若 $m\le K(n)$，取达到最大值的 $b$，则 $d_b\le b/m\le(1+1/m)^b-1$，取 $a=A(b)$ 即可。

反之，若证书中 $b\le n$，将 $a,b$ 同乘最小正整数 $j$ 使 $jb>n$，此时 $jb\le n+b\le2n$。不等式取相应幂即可。故可设 $n<b\le2n$ 且 $a=A(b)$。记 $S=(1+1/m)^b-1$。对 $2\le i\le b$ 有 $2\binom bi\le(b-1)\binom b{i-1}$，逐项相加得 $mS\le b+(b-1)S/2$。因 $S\ge d_b>0$，故 $m\le b/d_b+(b-1)/2\le b/d_b+n$。取整便得 $m\le K(n)+n$。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let A : ℕ → ℕ := fun b => Nat.log 2 (3 ^ b) + 1;
    let J : ℕ → ℕ := fun b => (b * 3 ^ b) / (2 ^ (A b) - 3 ^ b);
    let K : ℕ → ℕ := fun n => (Finset.Ioc n (2*n)).sup J;
    let W : ℕ → ℕ → Prop := fun n m => ∃ a b : ℕ, 0 < b ∧ b ≤ 2*n ∧ 3^b < 2^a ∧ 2^a * m^b ≤ 3^b * (m+1)^b;
    ∀ n m : ℕ, 0 < n → 0 < m → 2*n ≤ K n ∧ (m ≤ K n → W n m) ∧ (W n m → m ≤ K n + n))
~~~

</details>

## cross-powers

**双侧整数筛选的临界指数与时长截断**　条件等价定理　[L-collatz-cross-powers](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-cross-powers)

正整数上 T 把偶数减半，把奇数 x 送到 (3x+1)/2。对正整数 b，记 A(b) 为使 2ᵃ&gt;3ᵇ 的最小自然数 a，J(b)=⌊b·3ᵇ/(2^A(b)−3ᵇ)⌋。令 K(n) 为 n&lt;b≤2n 时 J(b) 的最大值。令 U(b)=⌊b·3ᵇ/(3ᵇ−2^(A(b)−1))⌋，R(n) 为 K(n)+n 与全部 1≤b≤2n 的 U(b) 中的最大值。从正数 x 走 n≥1 步，记两端较小者为 m、较大者为 M。若含两端的 n+1 项互异，均不低于 m，M≤2m 且 m≤R(n)，称此段入选。取自然数 u,v,p,q,D，其中 v,q,D 为正，pv&gt;q(u+v)。假设对所有正整数 a,b 均有 Dbᵘ|a ln2−b ln3|ᵛ≥1。证明两件事等价。一是有自然数 C 使所有入选段都满足 nᵖ≤CMᑫ，二是入选段的长度有统一自然数上界。

<details><summary>English statement and starting points</summary>

On positive integers T halves even x and sends odd x to (3x+1)/2. For b≥1 put A(b)=1+⌊log₂(3ᵇ)⌋ and J(b)=⌊b·3ᵇ/(2^A(b)−3ᵇ)⌋. Let K(n) be the maximum of J(b) for n&lt;b≤2n. Put U(b)=⌊b·3ᵇ/(3ᵇ−2^(A(b)−1))⌋ and let R(n) be the maximum of K(n)+n and all U(b) with 1≤b≤2n. Start at x≥1 and take n≥1 steps. Write m and M for the smaller and larger endpoints. Select the segment if all n+1 terms are distinct and at least m, M≤2m and m≤R(n). Let u,v,p,q,D be natural numbers with v,q,D positive and pv&gt;q(u+v). Assume Dbᵘ|a ln2−b ln3|ᵛ≥1 for all integers a,b≥1. Prove that the existence of a natural C with nᵖ≤CMᑫ on all selected segments is equivalent to a uniform natural bound on their lengths.

Rewrite the upper and lower adjacent powers of two using exponential gaps. The lower side involves 1−exp(−t) with t≤ln2. Bound R(n) to the power v before eliminating M. Keep the two-sided input explicit. The conclusion does not assert the growth estimate itself. For u=62, v=15, p=36 and q=7, the exponent surplus is one.

</details>

**如何着手**　分别把略高和略低于 3ᵇ 的相邻二幂写成指数差。下方二幂带来 1−exp(−t)，要用 t≤ln2。先控制 R(n) 的 v 次幂，再消去 M。请保留双侧下界这个显式输入，不能把筛选后的时长估计本身当作结论。举例取 u=62、v=15、p=36、q=7，此时两边的指数只相差一。

**纸面推导**

两侧指数 $a$ 分别为 $A(b)$ 与 $A(b)-1$，均正。记 $t=|a\ln2-b\ln3|$，它严格为正且小于 $\ln2$。上侧分母除以 $3^b$ 后是 $e^t-1\ge t$，下侧是 $1-e^{-t}=(e^t-1)e^{-t}\ge t/2$。故 $J(b)^v\le D b^{u+v}$，$U(b)^v\le2^vD b^{u+v}$。又 $J(2n)\ge2n$，所以 $K(n)+n\le2K(n)$，从而 $M^v\le 4^vD(2n)^{u+v}$。现在
$$ n^{pv}\le C^v(4^vD\,2^{u+v})^q n^{q(u+v)}. $$
指数差至少为一，约去后得到统一长度界。反之若长度至多 $N$，取 $C=N^p$ 即可。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let A : ℕ → ℕ := fun b => Nat.log 2 (3 ^ b) + 1;
    let J : ℕ → ℕ := fun b => (b * 3 ^ b) / (2 ^ (A b) - 3 ^ b);
    let K : ℕ → ℕ := fun n => (Finset.Ioc n (2*n)).sup J;
    let U : ℕ → ℕ := fun b => (b * 3 ^ b) / (3 ^ b - 2 ^ (Nat.log 2 (3 ^ b)));
    let R : ℕ → ℕ := fun n => max (K n + n) ((Finset.Icc 1 (2*n)).sup U);
    let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3*x+1)/2;
    let Q : ℕ → ℕ → Prop := fun x n =>
      0 < x ∧ 0 < n ∧ Set.InjOn (fun i : ℕ => T^[i] x) (Set.Iic n) ∧
      (∀ i : ℕ, i ≤ n → min x (T^[n] x) ≤ T^[i] x) ∧
      max x (T^[n] x) ≤ 2 * min x (T^[n] x) ∧ min x (T^[n] x) ≤ R n;
    let cutoff : ℕ → Prop := fun N => ∀ x n : ℕ, Q x n → n ≤ N;
    ∀ u v p q D : ℕ, 0 < v → 0 < q → 0 < D → q*(u+v) < p*v →
      (∀ a b : ℕ, 0 < a → 0 < b →
        1 ≤ (D : ℝ) * (b : ℝ)^u * |(a : ℝ)*Real.log 2 - (b : ℝ)*Real.log 3|^v) →
      ((∃ C : ℕ, ∀ x n : ℕ, Q x n → n^p ≤ C*(max x (T^[n] x))^q) ↔ (∃ N : ℕ, cutoff N)))
~~~

</details>

## cross-periodic

**一次有限截断直接控制所有正周期点**　条件定理　[L-collatz-cross-periodic](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-cross-periodic)

正整数上 T 把偶数减半，把奇数 x 送到 (3x+1)/2。对正整数 b，记 A(b) 为使 2ᵃ&gt;3ᵇ 的最小自然数 a，J(b)=⌊b·3ᵇ/(2^A(b)−3ᵇ)⌋。令 K(n) 为 n&lt;b≤2n 时 J(b) 的最大值。令 U(b)=⌊b·3ᵇ/(3ᵇ−2^(A(b)−1))⌋，R(n) 为 K(n)+n 与全部 1≤b≤2n 的 U(b) 中的最大值。从正数 x 走 n≥1 步，记两端较小者为 m、较大者为 M。若含两端的 n+1 项互异，均不低于 m，M≤2m 且 m≤R(n)，称此段入选。假设有自然数 N，所有入选段都不长于 N。证明任意经正步数回到自身的正整数都不超过 2^N·(2N·3^(2N)+N)。不假定任何对数逼近界。

<details><summary>English statement and starting points</summary>

On positive integers T halves even x and sends odd x to (3x+1)/2. For b≥1 put A(b)=1+⌊log₂(3ᵇ)⌋ and J(b)=⌊b·3ᵇ/(2^A(b)−3ᵇ)⌋. Let K(n) be the maximum of J(b) for n&lt;b≤2n. Put U(b)=⌊b·3ᵇ/(3ᵇ−2^(A(b)−1))⌋ and let R(n) be the maximum of K(n)+n and all U(b) with 1≤b≤2n. Start at x≥1 and take n≥1 steps. Write m and M for the smaller and larger endpoints. Select the segment if all n+1 terms are distinct and at least m, M≤2m and m≤R(n). Suppose every selected segment has length at most a given natural N. Prove that every positive integer returning to itself after a positive number of steps is at most 2^N·(2N·3^(2N)+N). No Diophantine estimate is assumed.

Cut a shortest cycle at its minimum and go as far as its immediate predecessor. Multiply step ratios around the full cycle to certify the minimum and use the binomial sandwich from cross-envelope. Avoid assuming that K is monotone. The aim is an explicit bound on every periodic point. Uniform truncation remains a separate sufficient condition.

</details>

**如何着手**　先在一圈的最小值处切开，从这里走到它的直接前驱。只对最短周期做此操作。整圈相乘可为最低点构造一个小分母证书，接着用 cross-envelope 的二项式夹逼。最后不要假设 K 随长度单调。目标是给全部周期点的显式界，只有入选段统一截断才是待寻找的充分条件。

**纸面推导**

取最短正周期 $d$，则前 $d$ 项互异，否则从重复位置续行到原起点即可得到更短返回。轮转至最低点 $m$。奇步严格上升，故 $m$ 的直接前驱必为 $2m$，而最低点自身必奇。特别 $d\ge2$。记 $n=d-1$，从 $m$ 到 $2m$ 的这 $n$ 步满足互异和端点条件。一圈奇输入数 $b$ 满足 $1\le b\le n$。逐步乘积给
$$3^b<2^d=\prod_{y\ \mathrm{odd}}(3+1/y)\le (3+1/m)^b\le 3^b(1+1/m)^b.$$
于是由 cross-envelope 的上界，$m\le K(n)+n\le R(n)$，该段入选，故 $n\le N$。直接由正整数分母得 $K(n)\le2n3^{2n}$。从 $m$ 经至多 $n$ 步走遍整圈，每步至多翻倍，遂得结论。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let A : ℕ → ℕ := fun b => Nat.log 2 (3 ^ b) + 1;
    let J : ℕ → ℕ := fun b => (b * 3 ^ b) / (2 ^ (A b) - 3 ^ b);
    let K : ℕ → ℕ := fun n => (Finset.Ioc n (2*n)).sup J;
    let U : ℕ → ℕ := fun b => (b * 3 ^ b) / (3 ^ b - 2 ^ (Nat.log 2 (3 ^ b)));
    let R : ℕ → ℕ := fun n => max (K n + n) ((Finset.Icc 1 (2*n)).sup U);
    let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3*x+1)/2;
    let Q : ℕ → ℕ → Prop := fun x n =>
      0 < x ∧ 0 < n ∧ Set.InjOn (fun i : ℕ => T^[i] x) (Set.Iic n) ∧
      (∀ i : ℕ, i ≤ n → min x (T^[n] x) ≤ T^[i] x) ∧
      max x (T^[n] x) ≤ 2 * min x (T^[n] x) ∧ min x (T^[n] x) ≤ R n;
    let cutoff : ℕ → Prop := fun N => ∀ x n : ℕ, Q x n → n ≤ N;
    ∀ N : ℕ, cutoff N → ∀ x d : ℕ, 0 < x → 0 < d → T^[d] x = x →
      x ≤ 2^N * (2*N * 3^(2*N) + N))
~~~

</details>

## cross-transfers

**同一截断同时控制双端低弧的峰和缩首违例**　条件定理　[L-collatz-cross-transfers](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-cross-transfers)

正整数上 T 把偶数减半，把奇数 x 送到 (3x+1)/2。对正整数 b，记 A(b) 为使 2ᵃ&gt;3ᵇ 的最小自然数 a，J(b)=⌊b·3ᵇ/(2^A(b)−3ᵇ)⌋。令 K(n) 为 n&lt;b≤2n 时 J(b) 的最大值。令 U(b)=⌊b·3ᵇ/(3ᵇ−2^(A(b)−1))⌋，R(n) 为 K(n)+n 与全部 1≤b≤2n 的 U(b) 中的最大值。从正数 x 走 n≥1 步，记两端较小者为 m、较大者为 M。若含两端的 n+1 项互异，均不低于 m，M≤2m 且 m≤R(n)，称此段入选。假设有自然数 N，所有入选段都不长于 N。令 Y=2N·3^(2N)+N，证明以下两点。其一，任取 t≥1 步正轨道，两端 m&lt;M≤2m 且内部均高于 M。若存在自然数 a,b 满足 1≤b≤2W、3ᵇ&lt;2ᵃ、2ᵃmᵇ≤(3m+1)ᵇ，其中 W 为前 t 个输入中的奇数个数，则全段最大值≤2^(N+1)Y。其二，取 d≥1，正奇数 z₀,…,z\_d=y 由 2^aᵢ·zᵢ₊₁=3zᵢ+1 相连，aᵢ 为正整数，y 严格低于所有前点，4y≤z₀≤5y，a₀≥3。若 y·2^(∑aᵢ)&lt;4·3ᵈ(y+d)，则 y≤Y。

<details><summary>English statement and starting points</summary>

On positive integers T halves even x and sends odd x to (3x+1)/2. For b≥1 put A(b)=1+⌊log₂(3ᵇ)⌋ and J(b)=⌊b·3ᵇ/(2^A(b)−3ᵇ)⌋. Let K(n) be the maximum of J(b) for n&lt;b≤2n. Put U(b)=⌊b·3ᵇ/(3ᵇ−2^(A(b)−1))⌋ and let R(n) be the maximum of K(n)+n and all U(b) with 1≤b≤2n. Start at x≥1 and take n≥1 steps. Write m and M for the smaller and larger endpoints. Select the segment if all n+1 terms are distinct and at least m, M≤2m and m≤R(n). Suppose every selected segment has length at most a given natural N. Set Y=2N·3^(2N)+N. Prove both bounds. First take any positive t-step orbit with t≥1, endpoints m&lt;M≤2m in either order, and interior terms above M. If there are natural a,b with 1≤b≤2W, 3ᵇ&lt;2ᵃ and 2ᵃmᵇ≤(3m+1)ᵇ, where W counts odd inputs before time t, its maximum is at most 2^(N+1)Y. Second, let d≥1 and join positive odds z₀,…,z\_d=y by 2^aᵢ·zᵢ₊₁=3zᵢ+1 for positive integer exponents. Suppose y is strictly below all earlier terms, 4y≤z₀≤5y and a₀≥3. If y·2^(∑aᵢ)&lt;4·3ᵈ(y+d), then y≤Y.

Both bounds use the same Y. In the first one apply cross-envelope to the given certificate. In the second change the starting point to (z₀−1)/4 and remove the first shortcut step so that equality with y at the modified start causes no repetition in the remaining segment. Neither argument may assume a return path.

</details>

**如何着手**　两个断言使用相同的 Y。第一条可直接把分母证书送入 cross-envelope。第二条先改起点为 (z₀−1)/4，再删去第一个快捷步，使末点即便等于新起点也不破坏剩余段的互异性。两条都须覆盖没有回程的真轨道。

**纸面推导**

任何入选段都有 $m\le R(n)\le 2n3^{2n}+n\le Y$，因为两个分母都是正整数。只要末点未提前出现，整段就互异。若 $i<j$ 处同值，续走到 $j$ 到达末点的时刻就得到一次更早的末点。

第一条中末点未早现，且 $W\le t$。题设的 $a,b$ 满足 cross-envelope 的上界条件，故该段入选。每步至多翻倍，起点至多 $2Y$，即得峰界。

第二条令 $A=\sum a_i$。由 $a_0\ge3$ 得 $z_0\equiv5\bmod8$，令 $v=(z_0-1)/4$，则 $v$ 为奇数，$y\le v\le(5y-1)/4$。由 $3z_0+1=4(3v+1)$，新弧从 $v$ 到 $y$ 的首赋值减二，其余不变，故走 $A-2$ 步。相乘及违例分别给
$$ 3^d<3^d(v/y)\prod_{w}(1+1/(3w))=2^{A-2}<3^d(1+d/y)\le3^d(1+1/y)^d,$$
其中 $w$ 遍历缩首后每条奇边的出发点。删去第一步后起点 $T(v)$ 严格大于 $y$ 且至多 $(15y+1)/8\le2y$。每个内部偶点都大于它后继的第一个奇点，故末点未早现。

所剩长度 $n=A-3$ 至少为一，且 $d\le n+1\le2n$。刚才的幂界以分母 $d$ 给 $y$ 一份证书，故 $y\le K(n)+n$，所剩段入选，$y\le Y$。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let A : ℕ → ℕ := fun b => Nat.log 2 (3 ^ b) + 1;
    let J : ℕ → ℕ := fun b => (b * 3 ^ b) / (2 ^ (A b) - 3 ^ b);
    let K : ℕ → ℕ := fun n => (Finset.Ioc n (2*n)).sup J;
    let U : ℕ → ℕ := fun b => (b * 3 ^ b) / (3 ^ b - 2 ^ (Nat.log 2 (3 ^ b)));
    let R : ℕ → ℕ := fun n => max (K n + n) ((Finset.Icc 1 (2*n)).sup U);
    let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3*x+1)/2;
    let Q : ℕ → ℕ → Prop := fun x n =>
      0 < x ∧ 0 < n ∧ Set.InjOn (fun i : ℕ => T^[i] x) (Set.Iic n) ∧
      (∀ i : ℕ, i ≤ n → min x (T^[n] x) ≤ T^[i] x) ∧
      max x (T^[n] x) ≤ 2 * min x (T^[n] x) ∧ min x (T^[n] x) ≤ R n;
    let cutoff : ℕ → Prop := fun N => ∀ x n : ℕ, Q x n → n ≤ N;
    let W := fun n x : ℕ => ((Finset.range n).filter (fun i => T^[i] x % 2 = 1)).card;
    let V := fun n x : ℕ => (Finset.range (n+1)).sup (fun i => T^[i] x);
    let G := fun t x : ℕ =>
      0 < t ∧ 0 < x ∧ x ≠ T^[t] x ∧
      max x (T^[t] x) ≤ 2 * min x (T^[t] x) ∧
      (∀ i : ℕ, 0 < i → i < t → max x (T^[t] x) < T^[i] x) ∧
      (∃ a b : ℕ, 0 < b ∧ b ≤ 2*W t x ∧ 3^b < 2^a ∧ 2^a * (min x (T^[t] x))^b ≤ (3*(min x (T^[t] x))+1)^b);
    let L := fun (d : ℕ) (z a : ℕ → ℕ) =>
      0 < d ∧ (∀ i ≤ d, z i % 2 = 1) ∧
      (∀ i < d, z d < z i ∧ 0 < a i ∧ 2^(a i) * z (i+1) = 3*z i+1) ∧
      4*z d ≤ z 0 ∧ z 0 ≤ 5*z d ∧ 3 ≤ a 0 ∧
      z d * 2^(∑ i ∈ Finset.range d, a i) < 4 * 3^d * (z d+d);
    ∀ N : ℕ, cutoff N → (let Y := 2*N*3^(2*N)+N;
      (∀ t x : ℕ, G t x → V t x ≤ 2^(N+1)*Y) ∧
      (∀ (d : ℕ) (z a : ℕ → ℕ), L d z a → z d ≤ Y)))
~~~

</details>

## cross-shifts

**两侧筛选排除全部固定错位的高位重现**　条件定理　[L-collatz-cross-shifts](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-cross-shifts)

正整数上 T 把偶数减半，把奇数 x 送到 (3x+1)/2。对正整数 b，记 A(b) 为使 2ᵃ&gt;3ᵇ 的最小自然数 a，J(b)=⌊b·3ᵇ/(2^A(b)−3ᵇ)⌋。令 K(n) 为 n&lt;b≤2n 时 J(b) 的最大值。令 U(b)=⌊b·3ᵇ/(3ᵇ−2^(A(b)−1))⌋，R(n) 为 K(n)+n 与全部 1≤b≤2n 的 U(b) 中的最大值。从正数 x 走 n≥1 步，记两端较小者为 m、较大者为 M。若含两端的 n+1 项互异，均不低于 m，M≤2m 且 m≤R(n)，称此段入选。假设有自然数 N，所有入选段都不长于 N。证明对每个自然数 j 均有自然数 H，使下列所有首达记录都满足 h≤H。这里 h≥3 且 h≡3 模 4，x 为 h&lt;x&lt;2h 的奇数，经 n≥1 步到 h 且此前各点均大于 h，|3h+1−2x|≤4j。H 不得依赖 x 或 n。

<details><summary>English statement and starting points</summary>

On positive integers T halves even x and sends odd x to (3x+1)/2. For b≥1 put A(b)=1+⌊log₂(3ᵇ)⌋ and J(b)=⌊b·3ᵇ/(2^A(b)−3ᵇ)⌋. Let K(n) be the maximum of J(b) for n&lt;b≤2n. Put U(b)=⌊b·3ᵇ/(3ᵇ−2^(A(b)−1))⌋ and let R(n) be the maximum of K(n)+n and all U(b) with 1≤b≤2n. Start at x≥1 and take n≥1 steps. Write m and M for the smaller and larger endpoints. Select the segment if all n+1 terms are distinct and at least m, M≤2m and m≤R(n). Suppose every selected segment has length at most a given natural N. Prove that for every natural j there is a natural H bounding h in all of the following records. Let h≥3 be 3 modulo 4 and let x be odd with h&lt;x&lt;2h. It reaches h in n≥1 steps with all earlier values above h, and |3h+1−2x|≤4j. The bound H may not depend on x or n.

Append one odd step at h, multiply the ratios 2T(y)/y and subtract the endpoint log ratio. Compare the odd count b to j. Small b leaves finitely many nearby clock pairs. For large b use K or U according to the sign. This rules out every bounded displacement under the cutoff without inferring nonzero cases from the zero case.

</details>

**如何着手**　在末点之后补一个奇步，乘起轨道上的 2T(y)/y，再扣除末端与起点的对数比。把奇点数 b 与 j 比较。b 小时只出现有限多组可能接近的时钟。b 大时按对数差的符号分别用 K 和 U。此题说明统一截断如何排除所有有界错位，不声称由零错位层即可排除其他层。

**纸面推导**

首达性保证前 $n+1$ 点全异，较小端为 $h$。添一步至 $V=(3h+1)/2$，计从 $x$ 到 $h$ 含两端的奇数个数 $b$，则 $1\le b\le n+1\le2n$。因为 $|V-x|\le2j$ 且两者均大于 $h$，有
$$ \Delta=(n+1)\ln2-b\ln3=\sum_{y\ \mathrm{odd}}\ln(1+1/(3y))-\ln(V/x),\qquad 0<|\Delta|\le(b/3+2j)/h. $$
非零由奇偶性保证。若 $b<12j$，则右边不超过 $6j$，所以 $(n+1)\ln2\le12j\ln3+6j$，只有有限对 $(n,b)$，用各自的非零差即得统一 $h$ 界。

若 $b\ge12j$ 则 $|\Delta|\le b/(2h)$。当 $\Delta>0$，由 $\ln(1+1/h)\ge1/(h+1)\ge1/(2h)$ 得 $2^{n+1}\le3^b(1+1/h)^b$，故 cross-envelope 给 $h\le K(n)+n$。当 $\Delta<0$，有 $2^{n+1}\le2^{A(b)-1}$，于是
$$ 0<1-\frac{2^{A(b)-1}}{3^b}\le1-e^\Delta\le|\Delta|\le b/h. $$
故 $h\le U(b)$。两种符号均有 $h\le R(n)$，原段入选，$n\le N$，因此 $h\le 2N3^{2N}+N$。将大小两部分取最大并上取整即可。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let A : ℕ → ℕ := fun b => Nat.log 2 (3 ^ b) + 1;
    let J : ℕ → ℕ := fun b => (b * 3 ^ b) / (2 ^ (A b) - 3 ^ b);
    let K : ℕ → ℕ := fun n => (Finset.Ioc n (2*n)).sup J;
    let U : ℕ → ℕ := fun b => (b * 3 ^ b) / (3 ^ b - 2 ^ (Nat.log 2 (3 ^ b)));
    let R : ℕ → ℕ := fun n => max (K n + n) ((Finset.Icc 1 (2*n)).sup U);
    let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3*x+1)/2;
    let Q : ℕ → ℕ → Prop := fun x n =>
      0 < x ∧ 0 < n ∧ Set.InjOn (fun i : ℕ => T^[i] x) (Set.Iic n) ∧
      (∀ i : ℕ, i ≤ n → min x (T^[n] x) ≤ T^[i] x) ∧
      max x (T^[n] x) ≤ 2 * min x (T^[n] x) ∧ min x (T^[n] x) ≤ R n;
    let cutoff : ℕ → Prop := fun N => ∀ x n : ℕ, Q x n → n ≤ N;
    ∀ N : ℕ, cutoff N → ∀ j : ℕ, ∃ H : ℕ, ∀ h x n : ℕ,
      3 ≤ h → h % 4 = 3 → h < x → x < 2*h → x % 2 = 1 → 0 < n →
      T^[n] x = h → (∀ i : ℕ, i < n → h < T^[i] x) →
      Nat.dist (3*h+1) (2*x) ≤ 4*j → h ≤ H)
~~~

</details>
