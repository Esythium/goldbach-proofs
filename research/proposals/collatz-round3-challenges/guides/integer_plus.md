# Collatz · integer_plus

[补卷索引](../README.md) · [第三辑普通题](https://github.com/Esythium/goldbach-proofs/tree/d85e26421826c4ab355f571fb1e00c24cccb9165/research/proposals/collatz-round3)

## integer-small-q

**挑战 · 开放** · `L-collatz-integer-small-q`

### 非整数层的大平均能否只出现在有界最短周期上

开放问题，真值未知。取长 n≥1 的循环二进字，位置从 0 起，含 K≥1 个 1，要求 D=2ⁿ−3ᴷ>0。对从 i 起的 n 位，令 Fᵢ 为每个 1 所在相对位置 t 的 2ᵗ·3ʲ 之和，j 数这 n 位中严格晚于 t 的 1。令 Q=D/gcd(D,F₀)，R 为 F₀ 至 Fₙ₋₁ 的去重集，p=|R|。对 R 中有序对 u,v 累加 gcd(D,|u−v|) 得 E，含对角。是否每个实数 ε>0 都有自然数 P，使所有满足 Q>1 且 E≥εDp² 的字都有 p≤P？同一 P 须覆盖所有这些字。否定需固定一个 ε>0 并给出 p 无界的反例族。

Open problem of unknown truth. Take a cyclic binary word of length n≥1 with K≥1 ones and D=2ⁿ−3ᴷ>0. In the n digits starting at i, let Fᵢ be the sum of 2ᵗ·3ʲ over positions t occupied by ones, with positions numbered from zero and j the number of later ones in those n digits. Put Q=D/gcd(D,F₀), let R be the set of distinct values among F₀ through Fₙ₋₁ and write p=|R|. Sum gcd(D,|u−v|) over ordered pairs u,v from R to obtain E, including the diagonal. For each real ε>0, is there a natural number P such that every word with Q>1 and E≥εDp² has p≤P? The same P must work for all these words. Refutation requires a fixed ε>0 and a family with unbounded p.

### 研究提示

本题开放，真值未知。先用大分母界把给定 ε 的可能分母截到有限范围，再固定 q=Q 检查去重后的分子是否能形成任意长的互素 3x+q 圈。证明须对每个 ε 统一限制 p，反驳只需找到一个固定 q>1 的互素圈族且最短周期无界。11100 有高平均，连写不增长 p。只研究模 q 游走会消去真实加项。若只完成 q=5，其他固定分母仍待处理。两向联系见 integer-layer-criterion，均未控制 q=1。

This problem is open and its truth is unknown. First truncate the possible denominators for a given ε using the large denominator estimate. At fixed q=Q, test whether the reduced numerators can give arbitrarily long coprime 3x+q cycles. A proof needs uniform control for every ε. Refutation needs just one fixed q>1 with coprime cycles of unbounded least period. Repeating the high scoring word 11100 leaves p unchanged. Residue walks erase the addend. Settling q=5 leaves other fixed denominators. The equivalence in integer-layer-criterion does not cover q=1.

**开放，真值未知。** 由 integer-layer-criterion，缺口落在任一固定 $q>1$ 的互素真整数圈上。大分母截断已经排除了让 $Q$ 随 $p$ 趋于无穷的反例路线。若否定该题，就有一个固定的 $\varepsilon>0$ 和任意大 $p$ 的例子。截断后可取同一个 $q$ 仍有无界 $p$。反过来只要一个这样的 $q$，便以 $\varepsilon=1/q$ 否定本题。

字 $11100$ 有 $D=Q=5$，$F_i$ 依次为 $19,31,49,76,38$。模 5 的三个非空组大小为 $2,2,1$，所以 $E=5\cdot9+16=61$。该字可反复连写，但 $p$ 仍为 5。比如 $E/(Dp^2)=61/125$ 已超过 $0.48$，所以把小分母直接压到任意固定正阈值以下的做法行不通。仍可研究固定 $q$ 下，真实关系 $2b_{i+1}=3^{s_i}b_i+s_iq$ 能否排除长原始圈。只保留模 $q$ 的乘法关系会消去加项，后面的余数游走给出放松后可有长例子的机制。

### Lean 目标 · `Conjectures.Collatz.IntegerSmallQ`

```lean
by
  classical
  exact (let U : ℕ → Finset ℕ → ℕ → Finset ℕ := fun n s i => (Finset.range n).filter (fun j => (i + j) % n ∈ s); let F : ℕ → Finset ℕ → ℕ → ℕ := fun n s i => (U n s i).sum (fun t => 2 ^ t * 3 ^ ((U n s i).filter (fun j => t < j)).card); let D : ℕ → Finset ℕ → ℕ := fun n s => 2 ^ n - 3 ^ s.card; let R : ℕ → Finset ℕ → Finset ℕ := fun n s => (Finset.range n).image (F n s); let E : ℕ → Finset ℕ → ℕ := fun d r => r.sum (fun u => r.sum (fun v => Nat.gcd d ((u - v) + (v - u)))); ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ (n : ℕ) (s : Finset ℕ), 0 < n → s ⊆ Finset.range n → 0 < s.card → 3 ^ s.card < 2 ^ n → let d := D n s; let p := (R n s).card; let q := d / Nat.gcd d (F n s 0); 1 < q → ε * (d : ℝ) * (p : ℝ) ^ 2 ≤ (E d (R n s) : ℝ) → p ≤ P)
```
