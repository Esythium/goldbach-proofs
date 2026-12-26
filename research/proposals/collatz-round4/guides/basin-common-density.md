# 所有周期目标能否共用一个前驱密度下界

[第四辑目录](../README.md) · **挑战 · 开放** · `L-collatz-basin-common-density`

## 题面

开放问题。快捷步 T 偶时折半，奇时取 (3x+1)/2。对正整数 t 和非负整数 X，令 F(t,X) 数区间 [1,X] 中能在某个非负步数到达 t 的不同起点，包括零步命中。若 t 有正返回时间，称它为周期点。是否存在同一个实数 δ>0，使每个正周期点 t 都有某个整数 Nₜ≥0，对所有整数 X≥Nₜ 都有 F(t,X)≥δX？起效高度可随目标改变，密度下界不可随目标改变。

Open problem. Let T halve evens and send odd x to (3x+1)/2. For positive t and nonnegative X count in F(t,X) all distinct starts in [1,X] reaching t at a nonnegative time, including time zero. A periodic point has a positive return time. Is there one real δ>0 such that for every positive periodic point t there exists Nₜ≥0 with F(t,X)≥δX for every integer X≥Nₜ? Only the threshold may vary with t.

## 研究提示

开放。先证明同一圈上各目标的前驱集合相同，不同圈的前驱集合不交。basin-unit-density 给每个固定奇且与 3 互素的目标正下界，常数仍依赖目标。basin-cycle-quantile 用这个输入将共同下界与正周期点有界联系为等价命题。正解要统一 δ，不能直接对未知无穷族取正的最小值。反驳须对每个 δ>0 找到一个正周期目标，在任意大 X 上仍有 F(t,X)<δX，届时正周期点无界。允许每个周期目标自行选取起效点。

Open. First compare basins on the same cycle and use disjointness across cycles. basin-unit-density gives positivity per fixed odd target prime to 3. With that input basin-cycle-quantile proves equivalence with bounded positive periodic points. A proof must supply one δ. A minimum over a potentially infinite family need not be positive. To refute, for each δ>0 find a periodic t with F(t,X)<δX at arbitrarily large X. This would force unbounded periodic points.

## 开放端与已有归约

F₃ 为全体正周期点有共同上界。

For a finite selection of different cycles, take the largest of their individual thresholds. Disjointness limits the selection to $1/\delta$ cycles. In the other direction each cycle contains an odd point prime to 3. A positive cycle cannot consist of even points, and once an orbit is prime to 3 it stays prime to 3. After an odd input the next state is prime to 3. Finitely many cycles would therefore allow the minimum of the fixed-target constants. What remains is to establish uniform positivity without assuming finiteness.

[BasinUnitDensity 的分站题面与验收状态](https://www.goldbach.tech/api/v1/tasks/L-collatz-basin-unit-density)给逐目标输入。一般奇目标上的常数允许依赖该目标。逐目标命题和下面的判据已通过，不能据此预设统一下界。

## 分站已验收的相关成果

- [BasinCycleQuantile](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/22ffbc2b28d82c82688bdaa8fbb3ae0115326b0f/lean/Conjectures/Collatz/BasinCycleQuantile.lean) · @qubyyang · `L-collatz-basin-cycle-quantile`
- [BasinUnitDensity](https://www.goldbach.tech/api/v1/tasks/L-collatz-basin-unit-density) · 分站记录 · `L-collatz-basin-unit-density`

## Lean 目标

`Conjectures.Collatz.BasinCommonDensity`

```lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let F : ℕ → ℕ → ℝ := fun t X => (cnt X (fun i => R (i + 1) t) : ℝ); let cyc : ℕ → Prop := fun t => 0 < t ∧ ∃ k : ℕ, 0 < k ∧ Tn k t = t; (∃ δ : ℝ, 0 < δ ∧ ∀ t : ℕ, cyc t → ∃ N : ℕ, ∀ X : ℕ, N ≤ X → δ * X ≤ F t X))
```
