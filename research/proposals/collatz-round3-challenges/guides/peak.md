# Collatz · peak

[补卷索引](../README.md) · [第三辑普通题](https://github.com/Esythium/goldbach-proofs/tree/d85e26421826c4ab355f571fb1e00c24cccb9165/research/proposals/collatz-round3)

## peak-guard-height

**挑战 · 开放** · `L-collatz-peak-guard-height`

### 通过有理数检验的双端低弧是否有统一峰界

开放问题，真值未知。正整数上，T 把偶数减半，把奇数 x 送到 (3x+1)/2。考察任意 t≥1 步真轨道段，两端为不同的奇数，均大于 1 且不被 3 整除。记较小端 m、较大端 n，要求 2n≤3m+1 且内部各点均大于 n。记 L 为前 t 个输入中奇数的个数，P 为含两端及偶点的全段最大值。仅取存在自然数 a,b 满足 1≤b≤2L、3ᵇ<2ᵃ、2ᵃmᵇ≤(3m+1)ᵇ 的段。是否存在一个正整数 c 使每条入选段都满足 P¹⁹≤cL²⁰？要推翻它，必须对每个正整数 c 找到一条入选段使 P¹⁹>cL²⁰。两种方向都允许，a,b 无须等于本段的 t,L，也不要求存在回程。

Open problem with unknown truth value. On positive integers T halves even inputs and sends odd x to (3x+1)/2. Consider any actual trajectory segment of t≥1 steps with distinct odd endpoints both greater than 1 and indivisible by 3. Write m and n for the smaller and larger endpoint. Require 2n≤3m+1 and every interior value to exceed n. Let L count odd inputs in the t steps and P be the maximum over all values including both endpoints and even values. Retain only segments admitting nonnegative integers a,b with 1≤b≤2L, 3ᵇ<2ᵃ and 2ᵃmᵇ≤(3m+1)ᵇ. Is there one positive integer c such that P¹⁹≤cL²⁰ on all retained segments? A refutation must yield a retained segment with P¹⁹>cL²⁰ for every positive integer c. Both orientations are allowed. The pair a,b need not equal t,L and no return path is required.

### 研究提示

本题开放，真值未知。假想非平凡圈可从最低和次低两点间取一条通过检验的弧。可先求对 m 允许的最小分母 β(m)，再尝试证明对充分大的 m，所有满足端点和内部条件的弧都有 2L<β(m)。删去分母条件会在每个固定 L 上遇到无界峰。起点小于 2¹⁸ 的有限检查有 6 条入选弧，其中 871 到 797 排除 c=1。要证伪须使入选真弧的 P¹⁹/L²⁰ 无界，仅排除一些常数不够。由 peak-guard-bridge 的条件归约，统一估计可推出正周期点有界，而无界开弧族未必形成周期。

This problem is open and its truth value is unknown. A hypothetical nontrivial cycle yields a retained arc between its two lowest points. First compute the least admissible denominator β(m) and try to show 2L<β(m) on all segments with the endpoint and interior conditions for sufficiently large m. Dropping the denominator test permits unbounded peaks at every fixed L. A finite check of starts below 2¹⁸ found six retained segments, with 871 to 797 excluding c=1. Refutation needs unbounded P¹⁹/L²⁰ on retained actual segments. Ruling out finitely many constants is insufficient. By the conditional implication in peak-guard-bridge, a uniform estimate would bound all positive periodic points. An unbounded family of open segments need not yield cycles.

开放，真值未知。这里 $a,b$ 不必是弧的实际步数或奇输入数，弧也无须有回程。要证伪必须对每个正整数 $c$ 找到一条入选弧，使 $P^{19}>cL^{20}$。有限例子只能排除指定常数。

**一个等价的检查入口。** 令 $\beta(m)$ 为 $R(m,a,b)$ 允许的最小分母。由 peak-guard-bridge，若问题为真，则 $L$ 一致有界。另一方面即使只知入选弧的 $m$ 有界，$x_0\le(3m+1)/2$ 就只有有限种可能。固定起点 $x_0$ 和终点 $x_t$ 后，终点不能在内部出现，所以至多一个长度可用。于是只有有限条入选弧，$L\ge1$ 可知原命题成立。因此可以直接攻如下问题
$$
\exists m_0\ \forall G\text{ 弧},\quad m>m_0\Longrightarrow 2L<\beta(m).
$$
若改从否定方向，只需构造 $m\to\infty$ 且 $2L\ge\beta(m)$ 的真弧族。依据是前述条件归约，不能以几条高峰代替无穷族。peak-guard-model 证明删去分母条件时必败。它也证明对每个固定 $d$，$m>2d\,4^{2d}$ 会排除 $L=d$ 的所有弧，故固定 $L$ 的知识不足。

**可复查的有限检查。** 取 $3\le x_0<2^{18}$ 的奇数并略去 3 的倍数。迭代到首次 $x_t\le x_0$ 为止，每一步都在更新内部最小值之前检测 $G$，故包含终止前可能出现的上行弧。所有被查起点都在 4096 步内终止。对每个 $1\le b\le2L$ 只需检验 $a=1+\lfloor\log_2(3^b)\rfloor$，由整数位长求得。96439 条满足 $G$ 的弧中，6 条入选。表中最后两列给最小分母的见证。
 
| 起点 | 终点 | t | L | P | a | b |
|---:|---:|---:|---:|---:|---:|---:|
| 7 | 5 | 7 | 4 | 26 | 5 | 3 |
| 31 | 23 | 56 | 35 | 4616 | 8 | 5 |
| 47 | 61 | 52 | 33 | 4616 | 27 | 17 |
| 71 | 61 | 51 | 32 | 4616 | 27 | 17 |
| 91 | 61 | 45 | 28 | 4616 | 27 | 17 |
| 871 | 797 | 35 | 22 | 95498 | 65 | 41 |

例如最后一行排除 $c=1$。上行样本也确实存在。此检查既不外推，也不能区分无穷多个稀疏的入选弧与有限多个入选弧。正面蕴含 $F_3$，负面若只给开弧，则不能推翻 $F_3$。

### Lean 目标 · `Conjectures.Collatz.PeakGuardHeight`

```lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun i x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) i; let W : ℕ → ℕ → ℕ := fun t x => ((Finset.range t).filter (fun i => X i x % 2 = 1)).card; let P : ℕ → ℕ → ℕ := fun t x => (Finset.range (t + 1)).sup (fun i => X i x); let G : ℕ → ℕ → Prop := fun t x => 0 < t ∧ 1 < x ∧ 1 < X t x ∧ x ≠ X t x ∧ x % 2 = 1 ∧ X t x % 2 = 1 ∧ x % 3 ≠ 0 ∧ X t x % 3 ≠ 0 ∧ 2 * max x (X t x) ≤ 3 * min x (X t x) + 1 ∧ (∀ i : ℕ, 0 < i → i < t → max x (X t x) < X i x); let R : ℕ → ℕ → ℕ → Prop := fun m a b => 0 < b ∧ 3 ^ b < 2 ^ a ∧ 2 ^ a * m ^ b ≤ (3 * m + 1) ^ b; let D : ℕ → ℕ → Prop := fun t x => G t x ∧ (∃ a b : ℕ, R (min x (X t x)) a b ∧ b ≤ 2 * W t x); ∃ c : ℕ, 0 < c ∧ ∀ x t : ℕ, D t x → (P t x) ^ 19 ≤ c * (W t x) ^ 20)
```
