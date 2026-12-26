# 从硬截断到几何加权的逆路径检验

[全辑索引](../README.md) · [逆间距与短窗里的同步前驱](inverse.md) · [逆间距的分布与局部重数](inverse_plus.md)

本页列出数学题面和研究提示。折叠的 Lean 部分是需要证明的命题类型。条件定理只证明显式前提下的结论。

- [任意次线性深度的逐末点二阶余项能否一致受控](#inverse-sublinear-bias)　开放问题 · 真值未定
- [硬截断的二阶余项强制几何加权在全部深度平坦](#inverse-geometric-test)　条件定理
- [用有限概率权检验几何逆树在全部深度的偏差](#inverse-finite-probes)　等价定理

正整数中不被 3 整除者称为单位，记全体单位为 $U$。快捷步 $T$ 将偶数减半，奇数 $x$ 送到 $(3x+1)/2$。$F(n,k,z)$ 数正整数中恰在第 $n$ 步位于 $z$，且前 $n$ 个输入恰有 $k$ 个奇数的起点。允许此前访问过 $z$，不要求回返，也不限定 $z$ 所在的大小区间。由于 $Tx\ge x/2$，计数只需到 $2^nz$。写 $q_k=2\cdot3^{k-1}$，以下 $k\ge1$。

对 $z\in U$，在 1 至 6 中恰有两个指数 $r<s$ 使 $2^b z$ 模 9 为 4 或 7。记 $\gamma(z)=(7-r-s)/2$。可直接由模 9 的幂循环核算。

| $z\bmod9$ | 1 | 2 | 4 | 5 | 7 | 8 |
|---|---|---|---|---|---|---|
| $(r,s)$ | (2,4) | (1,3) | (2,6) | (3,5) | (4,6) | (1,5) |
| $2\gamma$ | 1 | 3 | −1 | −1 | −3 | 1 |

从 $z$ 逆读一个奇输入时，总计倒走 $b\ge1$ 个快捷步，先逆用偶支 $b-1$ 次，再逆用奇支，得到 $(2^bz-1)/3$。要求 $2^bz\equiv1\bmod3$，若之后还有奇输入待反推，则必须保单位，即模 9 取 4 或 7。每一步都是正整数，末次允许非单位。完成 $k$ 次后，总间距若不超过 $n$，把剩余步数逆用偶支补在起点端。由奇输入位置可恢复全部间距，这恰好给出 $F(n,k,z)$。所有总长不超过 $n$ 的正 $k$ 元组对应于部分和构成的 $k$ 元子集，故 $F(n,k,z)\le\binom nk$。

下面第一题为开放问题。第二题从它推导必要条件，第三题仅在几何加权侧给出等价检验。这里不把加权平均恢复成某个精确预算的计数，也没有推出正周期点有界。

几何权下的算子一般不保持总质量。最后一题把有限集外的行权延拓为零，仍须把从集合内流出的质量计入误差 $D$。

## inverse-sublinear-bias

**任意次线性深度的逐末点二阶余项能否一致受控**　开放问题 · 真值未定　[L-collatz-inverse-sublinear-bias](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-inverse-sublinear-bias)

开放问题，真值未知。单位指与 3 互素的正整数。快捷步 T 对偶数减半，对奇数 x 取 (3x+1)/2。F(n,k,z) 数走 n 步到 z、前 n 个输入恰有 k 个奇数的正整数起点。令 γ(z)=(7−r−s)/2，r&lt;s 是 1 至 6 中使 2ᵇz 模 9 为 4 或 7 的两个 b。是否存在整数 M≥1 和实数 C&gt;0，使所有整数 k≥2、n≥Mk 和所有单位 z 都满足 |2·3^(k−1)F(n,k,z)/binom(n,k)−1−γ(z)k/n|≤C(k/n)²？binom 是二项式系数。z 无大小限制，允许此前已到达 z。

<details><summary>English statement and starting points</summary>

Open problem of unknown truth value. Units are positive integers not divisible by 3. The shortcut map T halves evens and sends odd x to (3x+1)/2. Let F(n,k,z) count positive starts reaching z after n steps with exactly k odd inputs among the first n. Define γ(z) by subtracting from 7 the sum of the two b in 1 through 6 with 2ᵇz modulo 9 equal to 4 or 7, then halving. Do there exist an integer M≥1 and a real C&gt;0 such that |2·3^(k−1)F(n,k,z)/binom(n,k)−1−γ(z)k/n|≤C(k/n)² for every k≥2, n≥Mk and every unit z, with n,k integers? Here binom is the binomial coefficient. There is no size restriction on z and earlier visits are allowed.

Open problem of unknown truth value. The bound in inverse-endpoint-bias reaches every fixed sublinear power. Start with k near n/ln n or use inverse-geometric-test to look for a persistent drift under geometric weights on unit-preserving paths. A proof must supply one pair M,C for the original counts. A disproof requires actual examples with n/k tending to infinity and the absolute error divided by (k/n)² unbounded. A fixed ratio or one numerical violation is insufficient. Failure of the weighted necessary condition would also refute the claim. Establishing that condition still leaves the hard cutoff. No periodicity is assumed.

</details>

**如何着手**　开放问题，真值未知。inverse-endpoint-bias 已在任意固定次线性幂次范围内给出二阶界。先考察 k 约为 n/ln n 的情形，或按 inverse-geometric-test 检查保单位逆路径在几何权下是否随深度持续偏移。若要证明题设，须为原计数给出同一对 M,C。反驳须有 n/k 趋于无穷而左侧除以 (k/n)² 无界的真实样本序列，单个固定比例或一次数值违规不足。若加权必要条件失败也能反驳，必要条件成立仍缺回到硬截断的一步。此题不要求周期点存在。

**已知切入点与缺口**

**开放，真值未知。** 令 $x=k/n$。若不存在所求常数，依次取 $M=C=j$，可找到 $n_j\ge j k_j$ 且误差除以 $x_j^2$ 大于 $j$ 的样本。反之这样的序列排除任意常数对。因此题设是对 $k=o(n)$ 的一致二阶控制。$k=1$ 不适用，例如 $z=1$ 时合法间距为偶数，$n$ 偶时 $2F/n=1$，减去 $1+\gamma(1)/n$ 后仍差 $1/(2n)$。

已有 inverse-endpoint-bias 的纸笔界是在整数 $L\ge4$、$2\le k\le3^{L(L+1)/2}$、$n\ge3^{L+4}k$ 下取 $C=400$。令 $L=\lfloor\log_3(n/k)\rfloor-4$ 即可覆盖 $k\le C_0 n^{1-\varepsilon}$ 的每个固定 $C_0>0,0<\varepsilon<1$，充分大 $n$ 即有效。若 $k=\lfloor n/\log n\rfloor$，允许的 $L$ 仅为 $O(\log\log n)$，于是 $3^{L(L+1)/2}=n^{o(1)}$，不能容纳这个 $k$。

具体缺口在中间层累积。混合计数法把一次替换差的前 $L$ 级抵消提出来，分别估计后要控制 $k\,3^{L(L+1)/2}x^{L-2}$。在上述对数例中，哪怕对所有实 $L$ 取最小值，其对数也至少为 $\log k-O((\log\log n)^2)$，仍趋于无穷。该上界失去作用不构成反例，还可能有跨级抵消。后两题给出一个从加权端排查的途径。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let F : ℕ → ℕ → ℕ → ℕ := fun n k z => ((Finset.Icc 1 (2 ^ n * z)).filter (fun x => V n x = z ∧ ((Finset.range n).filter (fun j => V j x % 2 = 1)).card = k)).card; let g : ℕ → ℝ := fun z => let A := (Finset.Icc 1 6).filter (fun b : ℕ => 2 ^ b * z % 9 ∈ ({4, 7} : Finset ℕ)); (7 - (A.sum (fun b => (b : ℝ)))) / 2; ∃ M : ℕ, ∃ C : ℝ, 1 ≤ M ∧ 0 < C ∧ ∀ n k z : ℕ, 2 ≤ k → M * k ≤ n → z % 3 ≠ 0 → let x : ℝ := (k : ℝ) / (n : ℝ); |((2 * 3 ^ (k-1) * F n k z : ℕ) : ℝ) / (Nat.choose n k : ℝ) - 1 - g z * x| ≤ C * x ^ 2)
~~~

</details>

## inverse-geometric-test

**硬截断的二阶余项强制几何加权在全部深度平坦**　条件定理　[L-collatz-inverse-geometric-test](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-inverse-geometric-test)

单位指与 3 互素的正整数。快捷步 T 对偶数减半，对奇数 x 取 (3x+1)/2。F(n,k,z) 数走 n 步到 z、前 n 个输入恰有 k 个奇数的正整数起点。令 γ(z)=(7−r−s)/2，r&lt;s 是 1 至 6 中使 2ᵇz 模 9 为 4 或 7 的两个 b。假设存在整数 M≥1 和实数 C&gt;0，使整数 k≥2、n≥Mk 和单位 z 都有 |2·3^(k−1)F(n,k,z)/binom(n,k)−1−γ(z)k/n|≤C(k/n)²，其中 binom 为二项式系数。对 0&lt;t&lt;1 记 δ=1−t。Pₜf(z)=3δΣ t^(b−1)f((2ᵇz−1)/3)，取使 2ᵇz 模 9 为 4 或 7 的正整数 b。证明存在 0&lt;t₀&lt;1 和 K&gt;0，使 t₀&lt;t&lt;1、整数 k≥1 和所有单位 z 同时满足 |Pₜᵏ1(z)−1−δγ(z)|≤Kδ²，从常函数 1 开始迭代。

<details><summary>English statement and starting points</summary>

Units are positive integers not divisible by 3. The shortcut map T halves evens and sends odd x to (3x+1)/2. Let F(n,k,z) count positive starts reaching z after n steps with exactly k odd inputs among the first n. Define γ(z) by subtracting from 7 the sum of the two b in 1 through 6 with 2ᵇz modulo 9 equal to 4 or 7, then halving. Assume there are an integer M≥1 and a real C&gt;0 such that |2·3^(k−1)F(n,k,z)/binom(n,k)−1−γ(z)k/n|≤C(k/n)² for all integers k≥2, n≥Mk and all units z, where binom denotes the binomial coefficient. For 0&lt;t&lt;1 write δ=1−t and define Pₜf(z)=3δΣ t^(b−1)f((2ᵇz−1)/3), summed over positive b with 2ᵇz modulo 9 equal to 4 or 7. Prove that there exist 0&lt;t₀&lt;1 and K&gt;0 such that |Pₜᵏ1(z)−1−δγ(z)|≤Kδ² for all t₀&lt;t&lt;1, all integers k≥1 and all units z. Iteration starts at the constant function 1.

This is an implication only. Its hard cutoff premise is the unresolved claim in inverse-sublinear-bias. Average over n using the binomial coefficient times a geometric weight, computing the mean and bounding the second moment of k/n. Use all positive gap vectors for short budgets. The last odd predecessor may be divisible by 3, so use the preceding step modulo 9 to cancel a first order discrepancy. Supply a conclusion uniform in depth. Refuting the premise alone does not refute the implication. An exponential separation of weighted extrema arbitrarily close to 1 would refute the premise.

</details>

**如何着手**　这里仅证明条件推论，硬截断假设是 inverse-sublinear-bias 中真值未知的问题。先对预算 n 用二项式系数乘几何权作概率平均，计算 k/n 的均值并控制它的二阶矩。短预算可用全部正间距向量控制。注意末次奇前驱允许落在 3 的倍数，要在前一层按模 9 消去一次误差。交付应给出对全部深度一致的结论。若只推翻假设，仍未推翻蕴含。加权极值若在任意靠近 1 处出现指数分离，可反驳原假设。

**纸面推导**

设所给硬截断假设成立。固定 $0<t<1$，写 $\delta=1-t$，$P=P_t$，$H_j=P^j\mathbf1$，$H_0=\mathbf1$。单步所有权之和至多 3，故作用于有界函数时绝对收敛。另定义普通末次权
$$U_t(z)=2\delta\sum_{b\ge1,\ 2^bz\equiv1\bmod3}t^{b-1}.$$
令 $Y_k=P^{k-1}U_t$。按导读的逆读双射，每条总间距 $s$ 的合法串出现在所有 $n\ge s$ 的计数中，故
$$Y_k(z)=q_k\delta^{k+1}\sum_{n\ge k}t^{n-k}F(n,k,z).$$
确实，右侧对该串给权 $q_k\delta^k t^{s-k}$，正是前 $k-1$ 步保单位、最后一步不筛单位的乘积权。各项非负，交换求和合法。

**负二项平均。** 对 $k\ge2$，以 $\pi_n=\delta^{k+1}\binom nk t^{n-k}$ 为 $n\ge k$ 上的概率。由 $k+1$ 个几何级数相乘得总和 1。乘 $k/n$ 将二项式换成 $\binom{n-1}{k-1}$，乘 $k(k-1)/(n(n-1))$ 则换成 $\binom{n-2}{k-2}$，于是
$$\mathbb E_\pi(k/n)=\delta,\qquad
\mathbb E_\pi[(k/n)^2]=\sum_n\pi_n(k/n)^2\le2\delta^2.$$
第二式用 $(k/n)^2\le 2k(k-1)/(n(n-1))$。因此 $Y_k$ 是 $q_kF/\binom nk$ 的概率平均，$n\ge Mk$ 部分对扣去首项后误差的贡献至多 $2C\delta^2$。

对 $k\le n<Mk$，用 $F\le\binom nk$ 及 $|\gamma|\le3/2$，未加权相对余项绝对值至多 $2\cdot3^k$。此段 $\sum\binom nk=\binom{Mk}{k+1}\le2^{Mk}$。令 $D=3\cdot2^M$，当 $D\delta\le1$ 时，该段对误差至多贡献
$$2\delta(D\delta)^k\le2D^2\delta^3.$$
所以 $|Y_k(z)-1-\delta\gamma(z)|\le(2C+2D^2)\delta^2$ 对所有 $k\ge2$ 和所有单位 $z$ 一致成立。

**取消末次例外。** $U_t$ 在 $z\equiv1,2\bmod3$ 上分别为 $2t/(1+t)$、$2/(1+t)$。因此对足够小的 $\delta$，有 $U_t\ge1/2$、$Y_k\le2$，由正性 $H_j\le2Y_{j+1}\le4$ 对所有 $j\ge1$ 成立，$H_0$ 也有此界。若只用 $U_t-\mathbf1=O(\delta)$，会损失一个阶。注意每个完整六项的两个合法偏移 $r,s$ 把状态分别送到两个不同的模 3 单位类，故
$$|P(U_t-\mathbf1)(z)|=\frac{3\delta^2|t^{r-1}-t^{s-1}|}{(1+t)(1-t^6)}\le3\delta^2.$$
对任意 $j\ge1$ 得
$$|Y_{j+1}-H_j|\le3\delta^2 H_{j-1}\le12\delta^2.$$
和前式合并，可取 $K=2C+2D^2+12$，再把 $t_0$ 取得足够靠近 1，得到结论。

**增长率的必要条件。** 记 $Z_j(z)$ 为所有保单位逆串的 $t^{\text{总间距}}$ 权和，末次也须保单位。则 $Z_j(z)=(t/(3\delta))^j H_j(z)$。对上述区间再作一次收缩，得 $1/2\le H_j(z)\le2$。固定其中任意 $t$，对 $z$ 取上下确界后再取 $j$ 次根，二者都趋于 $t/(3\delta)$。因此只要存在任意靠近 1 的参数使两条极端增长率不同，原假设即告失败。小参数处的严格分离不在这个必要条件的范围。即使增长率相等，取根仍会抹掉次指数波动，不能由本推导倒推出原估计。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let F : ℕ → ℕ → ℕ → ℕ := fun n k z => ((Finset.Icc 1 (2 ^ n * z)).filter (fun x => V n x = z ∧ ((Finset.range n).filter (fun j => V j x % 2 = 1)).card = k)).card; let g : ℕ → ℝ := fun z => let A := (Finset.Icc 1 6).filter (fun b : ℕ => 2 ^ b * z % 9 ∈ ({4, 7} : Finset ℕ)); (7 - (A.sum (fun b => (b : ℝ)))) / 2; let P : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun t f z => 3 * (1 - t) * (∑' j : ℕ, if 2 ^ (j+1) * z % 9 ∈ ({4, 7} : Finset ℕ) then t ^ j * f ((2 ^ (j+1) * z - 1) / 3) else 0); let H : ℝ → ℕ → ℕ → ℝ := fun t k z => ((P t)^[k]) (fun _ : ℕ => (1 : ℝ)) z; let a : ℝ → ℕ → ℝ := fun t z => 1 + (1-t) * g z; (∃ M : ℕ, ∃ C : ℝ, 1 ≤ M ∧ 0 < C ∧ ∀ n k z : ℕ, 2 ≤ k → M * k ≤ n → z % 3 ≠ 0 → let x : ℝ := (k : ℝ) / (n : ℝ); |((2 * 3 ^ (k-1) * F n k z : ℕ) : ℝ) / (Nat.choose n k : ℝ) - 1 - g z * x| ≤ C * x ^ 2) → (∃ t₀ K : ℝ, 0 < t₀ ∧ t₀ < 1 ∧ 0 < K ∧ ∀ t : ℝ, t₀ < t → t < 1 → ∀ k z : ℕ, 1 ≤ k → z % 3 ≠ 0 → |H t k z - a t z| ≤ K * (1-t) ^ 2))
~~~

</details>

## inverse-finite-probes

**用有限概率权检验几何逆树在全部深度的偏差**　等价定理　[L-collatz-inverse-finite-probes](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-inverse-finite-probes)

单位指与 3 互素的正整数。对 0&lt;t&lt;1 记 δ=1−t。Pₜf(z)=3δΣ t^(b−1)f((2ᵇz−1)/3)，取使 2ᵇz 模 9 为 4 或 7 的正整数 b。令 γ(z)=(7−r−s)/2，r&lt;s 是 1 至 6 中使 2ᵇz 模 9 为 4 或 7 的两个 b。记 a=1+δγ，1 是常函数。证明以下两条等价，常数可分别选取。第一，存在 0&lt;t₀&lt;1 和 K&gt;0，使 t₀&lt;t&lt;1 时，所有整数 k≥1 和单位 z 都有 |Pₜᵏ1(z)−a(z)|≤Kδ²。第二，存在 0&lt;τ&lt;1 和 C&gt;0，使 τ&lt;t&lt;1 时，对单位的有限集 S 上任意概率权 w，置 bᵤ=Σ w\_z Pₜ1\_{u}(z)，D=1+Σ w\_z Pₜ1(z)−2Σ min(wᵤ,bᵤ)，则 |Σ w\_z(Pₜa(z)−a(z))|≤Cδ²D。各和均在 S 上取，1\_{u} 是单点 u 的示性函数。

<details><summary>English statement and starting points</summary>

Units are positive integers not divisible by 3. For 0&lt;t&lt;1 write δ=1−t and define Pₜf(z)=3δΣ t^(b−1)f((2ᵇz−1)/3), summed over positive b with 2ᵇz modulo 9 equal to 4 or 7. Define γ(z) by subtracting from 7 the sum of the two b in 1 through 6 with 2ᵇz modulo 9 equal to 4 or 7, then halving. Put a=1+δγ, with 1 the constant function. Prove the following are equivalent with possibly different constants. First, some 0&lt;t₀&lt;1 and K&gt;0 give |Pₜᵏ1(z)−a(z)|≤Kδ² whenever t₀&lt;t&lt;1, k≥1 is integral and z is a unit. Second, for some 0&lt;τ&lt;1 and C&gt;0, whenever τ&lt;t&lt;1 and w is a probability weight on any finite set S of units, put bᵤ=Σ w\_z Pₜ1\_{u}(z) and D=1+Σ w\_z Pₜ1(z)−2Σ min(wᵤ,bᵤ). Then |Σ w\_z(Pₜa(z)−a(z))|≤Cδ²D. All sums run over S and 1\_{u} denotes the indicator of the singleton u.

Extend w by zero. Then D is the total absolute change of the row after one transition. For one direction average the iterates of 1. For the other extend the probe inequality to summable nonnegative rows, then add the transition rows starting at a point. The mass may change, so close a uniform recurrence. Prove both directions. A large ratio at one fixed parameter cannot refute a uniform assertion near 1. This tests the geometric estimate only. Unbounded ratios along parameters approaching 1 would also rule out the hard cutoff estimate via inverse-geometric-test.

</details>

**如何着手**　把 w 补零，D 就是一次转移前后两行权的绝对差之和。正向可用各深度像的算术平均，反向先把有限概率权推广到可求和的非负权，再让单点出发的各次转移行相加。转移总质量会变，须证明所得递推能统一闭合。交付两个方向，单个参数下出现大比值不足以反驳任一一致命题。这里仅检验几何加权后的偏差。若在趋近 1 时构造比值无界的有限概率权，可经 inverse-geometric-test 否定硬截断估计。

**纸面推导**

写 $P=P_t$，$H_j=P^j\mathbf1$，$a=\mathbf1+\delta\gamma$。以下只在 $U$ 上工作。对非负行权 $w$ 记 $(wP)(u)=\sum_z w_z P\mathbf1_{\{u\}}(z)$。行权总质量为 $\|w\|_1=\sum_z w_z$，带符号时范数改为绝对值之和。因 $P\mathbf1\le3$，有 $\|wP\|_1\le3\|w\|_1$，且对有界函数 $f$，
$$\langle wP,f\rangle=\langle w,Pf\rangle.$$
若 $w$ 是题面概率权，延拓为 $S$ 外为零，由 $|x-y|=x+y-2\min(x,y)$ 对非负数成立，得 $D=\|wP-w\|_1$。这里必须计入流向 $S$ 之外的权。

**由全深度估计到有限检验。** 令 $V_N=N^{-1}\sum_{j=1}^N H_j$。第一条给 $\|V_N-a\|_\infty\le K\delta^2$，而 $PV_N-V_N=(H_{N+1}-H_1)/N$ 一致趋零。于是
$$|\langle w,Pa-a\rangle|
\le |\langle wP-w,a-V_N\rangle|+|\langle w,PV_N-V_N\rangle|
\le K\delta^2D+o(1).$$
固定 $t,w$ 令 $N$ 趋于无穷即可取 $C=K$。

**反向。** 先由齐次性推广到任意非负有限行权。进一步给定非负可求和行权，按起点大小截断，由 $\|wP\|_1\le3\|w\|_1$ 和 $Pa-a$ 有界取极限，仍有
$$|\langle w,Pa-a\rangle|\le C\delta^2\|wP-w\|_1.$$
对给定单位 $z$，记 $e_z$ 为该点质量为 1 的行。取 $w=\sum_{j=0}^{m-1}e_zP^j$，$m\ge1$。这是非负可求和行，$wP-w=e_zP^m-e_z$，故
$$|P^ma(z)-a(z)|\le C\delta^2(H_m(z)+1).$$
$m=0$ 时左侧为零，同样成立。

还须把 $a$ 换成初始的常函数。由模 9 周期表，
$$H_1(z)=\frac{3(t^{r-1}+t^{s-1})}{1+t+t^2+t^3+t^4+t^5}.$$
在 $t=1$ 值为 1，导数为 $(r+s-7)/2=-\gamma(z)$。在 $1/2\le t\le1$，有限六种有理函数二阶导数有界，故 $\|H_1-a\|_\infty\le C_0\delta^2$。用正性得到
$$|H_{m+1}(z)-a(z)|\le\delta^2((C_0+C)H_m(z)+C).$$
将 $t$ 的下限提高至足够接近 1，使 $1+3\delta/2+(2C_0+3C)\delta^2\le2$。从 $H_0=1$ 归纳即得全部 $H_m\le2$，代回可取 $K=2C_0+3C$，证明等价。

**怎样算一次有限检验。** $P\mathbf1$ 已给出显式式子。$Pa$ 的筛选和更新后的 $\gamma$ 只需知道 $2^bz\bmod27$，故只须求前 18 个偏移的和再除以 $1-t^{18}$，因为 $2^9\equiv-1\bmod27$。对每对 $z,u\in S$，单点项只需检查 $2^bz=3u+1$ 是否有正整数 $b$，至多一项。因而有理 $t,w$ 可精确核算。若 $D=0$，左侧也为零。要否定一致性，须沿 $t\uparrow1$ 找到 $D>0$ 且左侧除以 $\delta^2D$ 无界的样本。

更具体地，这样的反例序列沿比值趋于无穷的子列须用越来越多的正权点。事实上，$P\gamma$ 在 $\delta\to0$ 时为 $O(\delta)$。这是因为在一个 18 项周期里，通过者的更新值恰遍历模 9 的全部六个单位，$\gamma$ 的六个值相加为零。因而 $P\gamma$ 的公式中，周期多项式在 1 处为零，另有因子 $3\delta/(1-t^{18})$ 有界。结合 $H_1-a=O(\delta^2)$ 即有 $Pa-a=O(\delta^2)$，对全部单位一致。故比值无界时可取子列使 $D\to0$。另一方面每个 $b_u\le3\delta$，因为固定 $z,u$ 的合法指数至多一个。取 $S$ 为正权支持，则
$$D\ge1-\sum_{u\in S}b_u\ge1-3\delta|S|.$$
所以沿该子列 $|S|\ge(1-o(1))/(3\delta)$。固定大小的样本无法产生这种反例。

**等价的不动函数表述。** 若第一条成立，前面的 $V_N$ 在可数的 $U$ 上逐点有界。对每个固定 $t$ 用对角法取逐点收敛子列，得到 $h_t$，仍有 $\|h_t-a\|_\infty\le K\delta^2$，在接近 1 时为正。由有界性和每行权可求和，先截断再取极限得到 $Ph_t=h_t$。反之有这样的不动函数时，直接把正向证明中的 $V_N$ 换成 $h_t$ 就得到第二条。单独存在某个正不动函数而没有一致的二阶误差控制，不足以完成这一步。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let g : ℕ → ℝ := fun z => let A := (Finset.Icc 1 6).filter (fun b : ℕ => 2 ^ b * z % 9 ∈ ({4, 7} : Finset ℕ)); (7 - (A.sum (fun b => (b : ℝ)))) / 2; let P : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun t f z => 3 * (1 - t) * (∑' j : ℕ, if 2 ^ (j+1) * z % 9 ∈ ({4, 7} : Finset ℕ) then t ^ j * f ((2 ^ (j+1) * z - 1) / 3) else 0); let H : ℝ → ℕ → ℕ → ℝ := fun t k z => ((P t)^[k]) (fun _ : ℕ => (1 : ℝ)) z; let a : ℝ → ℕ → ℝ := fun t z => 1 + (1-t) * g z; ((∃ t₀ K : ℝ, 0 < t₀ ∧ t₀ < 1 ∧ 0 < K ∧ ∀ t : ℝ, t₀ < t → t < 1 → ∀ k z : ℕ, 1 ≤ k → z % 3 ≠ 0 → |H t k z - a t z| ≤ K * (1-t) ^ 2) ↔ (∃ τ C : ℝ, 0 < τ ∧ τ < 1 ∧ 0 < C ∧ ∀ t : ℝ, τ < t → t < 1 → ∀ S : Finset ℕ, (∀ z ∈ S, z % 3 ≠ 0) → ∀ w : ℕ → ℝ, (∀ z ∈ S, 0 ≤ w z) → (∑ z ∈ S, w z) = 1 → let b : ℕ → ℝ := fun u => ∑ z ∈ S, w z * P t (fun i => if i = u then 1 else 0) z; let D : ℝ := 1 + (∑ z ∈ S, w z * H t 1 z) - 2 * (∑ u ∈ S, min (w u) (b u)); |∑ z ∈ S, w z * (P t (a t) z - a t z)| ≤ C * (1-t) ^ 2 * D)))
~~~

</details>
