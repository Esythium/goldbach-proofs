# Collatz · integer

[补卷索引](../README.md) · [第三辑普通题](https://github.com/Esythium/goldbach-proofs/tree/d85e26421826c4ab355f571fb1e00c24cccb9165/research/proposals/collatz-round3)

## integer-uniform

**挑战 · 开放** · `L-collatz-integer-uniform`

### 旋转分子公因数和的统一加性界

开放问题，真值未知。取任意长 n≥1 的循环二进字，位置从 0 起，含 K≥1 个 1，要求 D=2ⁿ−3ᴷ>0。对从 i 起的 n 位，令 Fᵢ 为每个 1 所在相对位置 t 的 2ᵗ·3ʲ 之和，j 数这 n 位中严格晚于 t 的 1。令 R 为 F₀ 至 Fₙ₋₁ 的去重集，p 为其大小。对 R 中全部有序对 u,v 累加 gcd(D,|u−v|) 得 E，含对角，每个对角项为 D。是否存在自然数 C，使每个这样的字都满足 2E≤D(p²+C)？C 独立于字、长度和 1 的个数，允许短字重复。反驳要求 2E/D−p² 在合格字上向上无界。

Open problem of unknown truth. Take a cyclic binary word of length n≥1 with K≥1 ones and D=2ⁿ−3ᴷ>0. In the n digits starting at i, let Fᵢ be the sum of 2ᵗ·3ʲ over positions t occupied by ones, with positions numbered from zero and j the number of later ones in those n digits. Let R be the set of distinct values among F₀ through Fₙ₋₁ and let p be its size. Sum gcd(D,|u−v|) over all ordered pairs u,v in R to obtain E, counting each diagonal term as D. Does there exist a natural number C such that 2E≤D(p²+C) for every such word? One C must cover all words, lengths and weights, including repeated words. Refutation requires 2E/D−p² to be unbounded above.

### 研究提示

本题开放，真值未知。依整数返回公式和 integer-criterion 的纸面双向归约，统一界将证明全体正周期点有界。可先用约数的欧拉函数和展开每个公因数，按每个约数统计同余组大小的平方和。分母大于 1 的半界已有纸证，仍缺对真整除词的统一控制。字 10 的重复排除了省略去重的做法，有限素数的整性也允许非整数有理圈。反驳须给出超额向上无界的合格字族，这也将推翻周期点有界。只发现一只新圈不足以反驳。

This problem is open and its truth is unknown. By the integer return identity and the paper equivalence in integer-criterion, a uniform estimate would bound all positive periodic points. Start by expanding each gcd into Euler totients and summing squares of residue counts at each divisor. A paper half bound covers denominators above one. Uniform control of integral words remains missing. Repeating 10 defeats counting with multiplicity, and integrality at fixed finitely many primes admits rational cycles. A family of admissible words with excess unbounded above would also disprove boundedness of periodic points. One new cycle is insufficient.

**开放，真值未知。** 对应的双向归约见 integer-criterion。可以将每对的公因数按所有正约数 $a\mid D$ 展开。由 $\sum_{a\mid z}\varphi(a)=z$ 得
$$E=\sum_{a\mid D}\varphi(a)\sum_{r=0}^{a-1}\#\{u\in R:u\equiv r\bmod a\}^2.$$
恒等式可按分母将 $1/z,\dots,z/z$ 约分分组得到。一个可检验的起点是估计大约数上相等余数对的个数，保留所有约数，并在同一字上合计。对 $Q>1$，半界已经够用。该界不能简单推广成 $E/(Dp^2)\le0.48$，因为 11100 给 $D=5$、$R=\{19,31,49,76,38\}$、$E=61$。字 10 连写任意多次都有 $p=2$ 和 $E=4D$，省略去重会使目标失败。

真正缺少的步骤是从全词截距结构独立控制可能有 $Q=1$ 的字。对这样的字，每个约数的余数表都集中在 0，任何只使用乘数同余递推的证明都会接受恒零余数序列。须用 $F_i$ 的实际值约束什么字允许该序列。反驳要求 $2E/D-p^2$ 在合格字上向上无界，等价于给出最短周期无界的真实圈。单个非平凡圈、固定有限范围内的极值以及只有局部相容条件的序列都不够。

### Lean 目标 · `Conjectures.Collatz.IntegerUniform`

```lean
by
  classical
  exact (let U : ℕ → Finset ℕ → ℕ → Finset ℕ := fun n s i => (Finset.range n).filter (fun j => (i + j) % n ∈ s); let F : ℕ → Finset ℕ → ℕ → ℕ := fun n s i => (U n s i).sum (fun t => 2 ^ t * 3 ^ ((U n s i).filter (fun j => t < j)).card); let D : ℕ → Finset ℕ → ℕ := fun n s => 2 ^ n - 3 ^ s.card; let R : ℕ → Finset ℕ → Finset ℕ := fun n s => (Finset.range n).image (F n s); let E : ℕ → Finset ℕ → ℕ := fun d r => r.sum (fun u => r.sum (fun v => Nat.gcd d ((u - v) + (v - u)))); ∃ C : ℕ, ∀ (n : ℕ) (s : Finset ℕ), 0 < n → s ⊆ Finset.range n → 0 < s.card → 3 ^ s.card < 2 ^ n → let d := D n s; let p := (R n s).card; 2 * E d (R n s) ≤ d * (p ^ 2 + C))
```
