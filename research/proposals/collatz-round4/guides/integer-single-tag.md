# 一阶奇偶观测能检出每个非整数有理圈吗

[第四辑目录](../README.md) · **挑战 · 开放** · `L-collatz-integer-single-tag`

## 题面

开放问题，真值未知。取长度 n≥1、含 K≥1 个 1 的本原二进字 s，下标循环，最小循环周期为 n。令 D=2ⁿ−3ᴷ>0。从 i 开始读一周，每个 1 在相对位置 u（自 0 计）贡献 2ᵘ·3ʲ，其中 j 数其后该周剩余的 1。记总和为 Fᵢ。若 D 不整除 F₀，在以下 n+1 个整数中是否必有一个不被 D 整除？第一个是所有 Fᵢ 的和，其余对每个平移 0≤t<n，合计满足 sᵢ₊ₜ=1 的所有 Fᵢ。每次仅合计一周，允许取平移 0。

Open problem. Take a binary word s of least cyclic period n≥1 with K≥1 ones and D=2ⁿ−3ᴷ>0. Read one lap from i. Each one at offset u from 0 contributes 2ᵘ·3ʲ with j the number of later ones in that lap. Let Fᵢ be the sum. Indices are cyclic. If D does not divide F₀, must at least one of the following n+1 sums fail to be divisible by D? Use the total of all Fᵢ and, for each 0≤t<n, the sum of Fᵢ over the positions with sᵢ₊ₜ=1. Count one lap and include shift zero.

## 研究提示

开放，真值未知。由旋转分子先按 2Fᵢ₊₁=3^(sᵢ)Fᵢ+Dsᵢ 生成一周。总和过筛后再算所有循环相关，也可用模素数的移位秩筛。字长至 26 的有限检查中，4 个非整类骗过总和，全被某个平移检出。长度 465 的样本漏掉因子 5，仍暴露非整。证明全称命题能将本原圈的非整检验降至一阶。反驳只需一个合格字，逐条验 D∤F₀ 且所有读数均被 D 整除。两种结果都不单独决定正周期点有界性。单个素因子失察只能用于排查。

Open. Use the rotation formula 2Fᵢ₊₁=3^(sᵢ)Fᵢ+Dsᵢ, then test the total and all cyclic correlations. Modular ranks can filter candidates. Through length 26 four nonintegral classes passed the total but failed a shift. A length 465 example loses a factor 5 yet exposes nonintegrality. A proof reduces detection to order one. One primitive word with D∤F₀ and every sum divisible by D refutes the test. Neither verdict alone settles boundedness of positive periodic points.

## 开放端与有限测试

The rational orbit has entries $F_i/D$. The common reduced denominator is $Q=D/\gcd(D,F_0)$. This is the order-one question from the arithmetic observations on cycles (FC6). The empty filter matters. If $Q>1$, the question asks for at least one nonintegral reading. A failure to recover the full denominator is a weaker event.

令 $w_i=F_i/\gcd(D,F_0)$。候选反例要使 $Q$ 同时整除总和与每份一阶筛选和。必要条件可对 $Q$ 的每个素因子分别检查，最后仍要回到原整数整除式。可以从一个总和已经整除的字 `00010011101` 试验，它的 $Q=19$，仍有一阶读数非整。详见[小规模筛查与长度 465 的样本](../examples.md)。该附录只作方法对照。

A positive first-order result would allow the logarithmic test in [tag recovery](integer-tag-recovery.md) to be shortened for **detection** once nonintegrality holds. It would give no independent reason for every sufficiently long word to represent a nonintegral orbit.

本题取材于算术观测代数对循环字与真弧的研究。

## 分站已验收的相关成果

- [IntegerRotation](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/01dd3f2084d79b465c6e717e38ff9d39de3093ba/lean/Conjectures/Collatz/IntegerRotation.lean) · @yubosun123 · `L-collatz-integer-rotation`

## Lean 目标

`Conjectures.Collatz.IntegerSingleTag`

```lean
by
  classical
  exact ( let U : ℕ → Finset ℕ → ℕ → Finset ℕ := fun n s i => (Finset.range n).filter (fun j => (i + j) % n ∈ s); let F : ℕ → Finset ℕ → ℕ → ℕ := fun n s i => (U n s i).sum (fun t => 2 ^ t * 3 ^ ((U n s i).filter (fun j => t < j)).card); let D : ℕ → Finset ℕ → ℕ := fun n s => 2 ^ n - 3 ^ s.card; 
    let Good : ℕ → Finset ℕ → Prop := fun n s =>
      0 < n ∧ s ⊆ Finset.range n ∧ 0 < s.card ∧ 3 ^ s.card < 2 ^ n ∧
      ∀ h : ℕ, 0 < h → h < n → ∃ i : ℕ, i < n ∧ ¬ (i ∈ s ↔ (i+h) % n ∈ s);
    
    let B : ℕ → Finset ℕ → Finset ℕ → ℕ := fun n s J =>
      ∑ i ∈ Finset.range n, if ∀ t ∈ J, (i+t) % n ∈ s then F n s i else 0;
    let Test : ℕ → Finset ℕ → ℕ → ℕ → Prop := fun n s k b =>
      ∀ J : Finset ℕ, J ⊆ Finset.range n → J.card ≤ k → D n s ∣ b * B n s J;
    
    ∀ (n : ℕ) (s : Finset ℕ), Good n s → ¬ D n s ∣ F n s 0 → ¬ Test n s 1 1)
```
