# 不等距抽样的整性判据与严格进位间隙

[第四辑目录](../README.md) · **普通 · 附证明思路** · `L-collatz-integer-block-gap`

## 题面

取长度 n≥1、含 K≥1 个 1 的本原二进字 s，下标循环，最小循环周期为 n。令 D=2ⁿ−3ᴷ>0。从 i 开始读一周，每个 1 在相对位置 u（自 0 计）贡献 2ᵘ·3ʲ，其中 j 数其后该周剩余的 1。记总和为 Fᵢ。令 eᵢ 为 Fᵢ 到最近 D 的倍数的距离。在一周上任取 r≥1 段，分点为非负整数 b₀<…<bᵣ=b₀+n。第 i 段长度 ℓᵢ=bᵢ₊₁−bᵢ，kᵢ 数从 bᵢ 到 bᵢ₊₁−1 的 1。证明 D 整除 F₀ 当且仅当对每段均有 3^kᵢ·e(bᵢ)+2^ℓᵢ·e(bᵢ₊₁)<D。允许只抽一个日期再绕满一周。

Take a binary word s of least cyclic period n≥1 with K≥1 ones and D=2ⁿ−3ᴷ>0. Read one lap from i. Each one at offset u from 0 contributes 2ᵘ·3ʲ with j the number of later ones in that lap. Let Fᵢ be the sum. Indices are cyclic. Let eᵢ be the distance from Fᵢ to the nearest multiple of D. Use r≥1 blocks with nonnegative cuts b₀<…<bᵣ=b₀+n. Block i has length ℓᵢ=bᵢ₊₁−bᵢ and kᵢ ones at positions bᵢ through bᵢ₊₁−1. Prove that D divides F₀ iff 3^kᵢ·e(bᵢ)+2^ℓᵢ·e(bᵢ₊₁)<D for each block. A single full-lap block is allowed.

## 研究提示

先令 uᵢ 是 Fᵢ 对最近 D 倍数的有符号余差。将旋转递推沿每块展开，证明块末余差乘 2 的相应幂与块首余差乘 3 的相应幂相差 D 的倍数。严格界使这个差为零。再绕整圈相乘，并用公共分母传回未抽日期。请证明任意分割下的双向判据。字 100 逐日抽样会在非整时取等，不能把严格号放宽。该判据给稀疏样本一个可验证阈值，还不能推得所有充分长的圈必定非整。当只抽一个日期时，首尾两项都会读取这一日期，不能省略其中一项。

Choose signed errors from nearest multiples of D. Expand the rotation recurrence across a block. The endpoint errors scaled by the powers of 2 and 3 differ by a multiple of D. The strict bound forces equality. Iterate round the cycle and transfer integrality to the unsampled dates. Prove both directions for every partition. The word 100 with daily sampling defeats a non-strict test. This is a sparse observation criterion and still leaves exclusion of long integral cycles open.

## 纸面论证

For any cuts $b_i$ choose signed residues $u_i$ of $F_{b_i}$ with $|u_i|=e_{b_i}$, taking the same value at the two endpoints of the lap. Modulo $D$ we have $2F_{j+1}=3^{s_j}F_j$. On block $i$ this implies
$$
 D\mid 2^{\ell_i}u_{i+1}-3^{k_i}u_i.
$$
If the displayed strict bound holds, the difference vanishes as an integer. Composing these identities around one lap gives $(2^n-3^K)u_0=0$, hence $u_0=0$. Since $D$ is coprime to 6, integrality transfers both ways along every edge. Conversely $D\mid F_0$ makes every error zero.

取 `100`，有 $D=5$，分子依次为 $1,4,2$，误差依次为 $1,1,2$。按天分块得左端 $5,5,4$，非整圈会通过非严格版本。此例也表明须保留相邻两个样本的联合误差。

本题取材于算术观测代数对循环字与真弧的研究。

## 分站已验收的相关成果

- [IntegerRotation](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/01dd3f2084d79b465c6e717e38ff9d39de3093ba/lean/Conjectures/Collatz/IntegerRotation.lean) · @yubosun123 · `L-collatz-integer-rotation`

## Lean 目标

`Conjectures.Collatz.IntegerBlockGap`

```lean
by
  classical
  exact ( let U : ℕ → Finset ℕ → ℕ → Finset ℕ := fun n s i => (Finset.range n).filter (fun j => (i + j) % n ∈ s); let F : ℕ → Finset ℕ → ℕ → ℕ := fun n s i => (U n s i).sum (fun t => 2 ^ t * 3 ^ ((U n s i).filter (fun j => t < j)).card); let D : ℕ → Finset ℕ → ℕ := fun n s => 2 ^ n - 3 ^ s.card; 
    let Good : ℕ → Finset ℕ → Prop := fun n s =>
      0 < n ∧ s ⊆ Finset.range n ∧ 0 < s.card ∧ 3 ^ s.card < 2 ^ n ∧
      ∀ h : ℕ, 0 < h → h < n → ∃ i : ℕ, i < n ∧ ¬ (i ∈ s ↔ (i+h) % n ∈ s);
    
    ∀ (n : ℕ) (s : Finset ℕ), Good n s →
      let d := D n s;
      let err : ℕ → ℕ := fun i => min (F n s i % d) (d - F n s i % d);
      let K : ℕ → ℕ → ℕ := fun i j => ((Finset.Ico i j).filter (fun h => h % n ∈ s)).card;
      ∀ (r : ℕ) (b : ℕ → ℕ), 0 < r → b r = b 0 + n → (∀ i : ℕ, i < r → b i < b (i+1)) →
      ((d ∣ F n s 0) ↔ (∀ i : ℕ, i < r →
        3 ^ (K (b i) (b (i+1))) * err (b i) +
        2 ^ (b (i+1) - b i) * err (b (i+1)) < d)))
```
