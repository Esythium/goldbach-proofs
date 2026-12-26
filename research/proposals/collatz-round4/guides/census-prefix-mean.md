# 首入计数在最优前缀下的全行均值

[第四辑目录](../README.md) · **挑战 · 开放** · `L-collatz-census-prefix-mean`

## 题面

开放问题。快捷步 T 偶时折半，奇时取 (3x+1)/2。对整数 t≥2 取 J=9ᵗ，h=J−3^(t+1)。合格的奇数 0≤b<2ʰ 在前 h 个输入中恰有 t 个奇数。R(t,b) 数 [2ᴶ,2^(J+1)) 内模 2ʰ 余 b 且第 J+2 步首次进入周期至多 J 的正圈的起点。令 mₜ 为 ln(1+R(t,b))/(t² ln3) 在合格 b 上的最小值。令 a=40/19，c=a/exp(1−1/a)−1。是否对每个实数 ε>0，所有充分大整数 X 均有从 t=2 到 X 的 mₜ 之和至多 (c+ε)X？

Open problem. Let T halve evens and send odd x to (3x+1)/2. For integer t≥2 put J=9ᵗ and h=J−3^(t+1). Allow odd 0≤b<2ʰ with t odd inputs among the first h. Count in R(t,b) starts in [2ᴶ,2^(J+1)) congruent to b modulo 2ʰ that first enter a positive cycle of period at most J at step J+2. Minimize ln(1+R(t,b))/(t² ln3) over eligible b to obtain mₜ. Put a=40/19 and c=a/exp(1−1/a)−1. For every real ε>0 and all sufficiently large integers X, is the sum of mₜ for t=2 through X at most (c+ε)X?

## 研究提示

开放。census-mean-cutoff 已把这个均值上界与正周期点有界互相归约。先按前缀后的状态把首入事件分层，比较相邻 t 的最优值和累计代价。每个倍增窗只找一条低行不足以直接控制其余行的总量，需有全和估计。统一的渐近上界将证明正周期点有界。反驳要固定 ε>0 并使无界多个 X 的整段和超过界，届时正周期点无界。单个高行或单个坏前缀均不够。每一行可以分别更换最优前缀，但不能跳过代价高的行。空前缀不合格。

Open. census-mean-cutoff proves equivalence with bounded positive periodic points. Group entries by the state after the prefix and compare costs of successive optimized rows. A cheap row in each doubling window gives no direct control of the other rows. The stated asymptotic bound proves boundedness. Refutation requires a fixed ε>0 and arbitrarily large X with excess in the entire sum, implying unbounded periodic points. One large row or one bad prefix is insufficient.

## 开放端与已有归约

F₃ 为全体正周期点有共同上界。

A first entry at time $J+2$ is checked by membership then and nonmembership at $J+1$, since the union of cycles of period at most $J$ is forward invariant. The admissible set is nonempty. Choose a parity word of length $h$ starting in one with exactly $t$ ones, possible since $h\ge t$, and take its unique representative modulo $2^h$. Minimization takes place separately in every row. The outer estimate is on the sum over **all** rows.

已有稀疏前缀挑战使用单个倍增窗内的低行。这里需直接处理所有行。两种入口有共同的等价归约，但待估计的统计量和允许的例外不同。

## 分站已验收的相关成果

- [CensusMeanCutoff](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6ef6283bc73cb7218cf2bb4d44aa4b0e5332799/lean/Conjectures/Collatz/CensusMeanCutoff.lean) · @zsyty · `L-collatz-census-mean-cutoff`
- [CensusSparseCutoff](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ca36c526a995c280fb00860222c59a29be90d28c/lean/Conjectures/Collatz/CensusSparseCutoff.lean) · @william-mmst · `L-collatz-census-sparse-cutoff`

## Lean 目标

`Conjectures.Collatz.CensusPrefixMean`

```lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); let K : ℕ → ℕ → ℕ := fun n x => (W n x).card; let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => (Tn a y : ℕ) = y)).card); let Y : ℕ → ℕ → Bool := fun r y : ℕ => P r (Tn 2 y) && !(P r (T y)); let C : ℕ → ℕ → ℕ → ℕ → ℕ := fun n h b r => ((I n).filter (fun x => x % (2 ^ h) = b ∧ Y r (Tn n x) = true)).card; let J : ℕ → ℕ := fun t => 9 ^ t; let h : ℕ → ℕ := fun t => J t - 3 ^ (t + 1); let V : ℕ → ℕ → Prop := fun t b => b < 2 ^ (h t) ∧ b % 2 = 1 ∧ K (h t) b = t; let R : ℕ → ℕ → ℕ := fun t b => C (J t) (h t) b (J t); let m : ℕ → ℝ := fun t => Real.log (1 + ((sInf {n : ℕ | ∃ b : ℕ, V t b ∧ R t b = n} : ℕ) : ℝ)) / ((t : ℝ) ^ 2 * Real.log 3); let a : ℝ := 40 / 19; let c : ℝ := a / Real.exp (1 - 1 / a) - 1; (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X → (∑ t ∈ Finset.Icc 2 X, m t) ≤ (c + ε) * (X : ℝ)))
```
