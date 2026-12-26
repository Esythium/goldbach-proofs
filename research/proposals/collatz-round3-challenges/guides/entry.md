# Collatz · entry

[补卷索引](../README.md) · [第三辑普通题](https://github.com/Esythium/goldbach-proofs/tree/d85e26421826c4ab355f571fb1e00c24cccb9165/research/proposals/collatz-round3)

## f3-periodic-bound

**挑战 · 开放** · `L-collatz-f3-periodic-bound`

### F₃ 原命题的直接交卷入口

开放问题 F₃，真值未知。快捷步 T 将偶数减半，奇数 n 送到 (3n+1)/2。若正整数 x 在某个正步数 k 后回到自身，就称 x 为正周期点。是否存在一个统一的自然数 M，使所有这样的 x 都满足 x≤M？允许 k 是最小正周期的任意正整数倍。上界必须同时适用于所有起点与返回时间，不要求指定其数值。这也就是按旋转只计一次的本原正整数圈只有有限多个。

Open problem F₃, truth unknown. Let T halve even n and send odd n to (3n+1)/2. Is there one natural M such that for all positive x and k with Tᵏx=x we have x≤M? A return need not have minimal period. Equivalently, are there only finitely many primitive positive cycles up to rotation? No explicit numerical bound is requested.

### 研究提示

开放，真值未知。根据已证的 ReturnPolynomial，可先固定 j，数区间 [2ʲ,2ʲ⁺¹) 中第 j+2 步首次进入周期至多 j 的正整数圈的起点。若这个数对所有 j 都不超过同一个多项式，便证明 F₃。单查有限多个 j 不够。反驳须对任意上界找到更大的正周期点，这也将推翻逐点到 1。一只非平凡圈不足以反驳 F₃，重复绕行不增添周期点。即使证得 F₃，仍须排除余下可能的非平凡圈和逃逸轨道。

Open, truth unknown. Use the proved ReturnPolynomial. For fixed j count seeds in [2ʲ,2ʲ⁺¹) first entering a positive cycle of period at most j at step j+2. One polynomial bound for all j proves F₃. Finitely many tests do not suffice. A refutation needs arbitrarily large positive periodic points and would disprove convergence of every seed to 1. One extra cycle is insufficient, and repeated laps add no points. Even with F₃ one must still exclude possible extra cycles and escaping orbits.

### Lean 目标 · `Conjectures.Collatz.F3PeriodicBound`

```lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; ∃ M : ℕ, ∀ x k : ℕ, x ≥ 1 → k > 0 → Tn k x = x → x ≤ M)
```
