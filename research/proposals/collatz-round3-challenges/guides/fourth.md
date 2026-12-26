# Collatz · fourth

[补卷索引](../README.md) · [第三辑普通题](https://github.com/Esythium/goldbach-proofs/tree/d85e26421826c4ab355f571fb1e00c24cccb9165/research/proposals/collatz-round3)

## fourth-window-floor

**挑战 · 开放** · `L-collatz-fourth-window-floor`

### 全体真实首入路径在一个窗口内能否保留足够多的末点

开放问题，真值未知。快捷映射 T 偶数减半，奇数 x 送到 (3x+1)/2。Jₙ(x) 的两项为前 n 个输入中奇数的个数与 Tⁿ(x mod 2ⁿ)，从时刻 0 起，取最小非负余数。Pᵣ 含在 1 至 r 步内回返的正整数。令 r=3ᵐ，n=400r²。Aₘ 数 [2^(2n),2^(2n+1)) 内第 2n+2 步在 Pᵣ 而第 2n+1 步不在 Pᵣ 的整数起点。Rₘ 数其中 Jₙ 相同的有序起点对，允许重复。是否存在正整数 C，使每个整数 L≥1 都有一个整数 L≤m≤2L 满足 4ᵐAₘ²≤C·5ᵐRₘ？Aₘ=0 时不等式成立。同一 C 用于全部 L。

Open problem of unknown truth. The shortcut map T halves even inputs and sends odd x to (3x+1)/2. Write Jₙ(x) for the pair consisting of the number of odd inputs at times 0 through n−1 and Tⁿ(x mod 2ⁿ), using the least nonnegative remainder. Let Pᵣ consist of positive integers returning to themselves in 1 to r steps. Set r=3ᵐ and n=400r². Let Aₘ count integer starts in [2^(2n),2^(2n+1)) that are in Pᵣ at time 2n+2 but outside it at time 2n+1. Let Rₘ count ordered pairs of these starts with equal Jₙ, allowing repetition. Is it true that there is a positive integer C such that every integer L≥1 admits an integer m between L and 2L inclusive with 4ᵐAₘ²≤C·5ᵐRₘ? Empty tables satisfy the inequality. The same C must work for every L.

### 研究提示

本题开放，真值未知。由 fourth-window-bridge，证明全称下界即证全体正周期点有界。反驳须对每个正整数 C 给出一个 L，使整窗各 m 都严格失败，这会推出正周期点无界。先把表按末点拆开，检查各末点的切口标签分布能否在同一批标签上叠加。单末点双侧界已排除对任意筛选照搬下界。只靠奇偶字唯一性也不够。仍可研究周期筛选本身的约束。固定 C 的单窗失败、改过的映射或有限算例不能判定原题。只得固定上限估计还缺跨窗一致性。

This is open and its truth is unknown. By fourth-window-bridge a proof gives bounded positive periodic points. Refutation needs, for every positive integer C, some L with strict failure at every m in the window, which would imply unbounded periodic points. Split by endpoint and test whether the conditional label laws accumulate on common labels. The single endpoint bound rules out the same claim for arbitrary filters, so the parity bijection alone cannot suffice. Special constraints from periodic selection remain available. A failed window for one C, an altered map or finite data cannot decide this problem. A fixed cap still lacks uniformity.

这是开放目标，真值未知。上一等价式的证明不提供独立下界。非空时 $R_m/A_m^2$ 是独立有放回抽两份入选历史后交换前 $n$ 个奇偶输入、各自保留原末点的概率。没有要求新历史与旧历史相异。由于保留的是原末点，后两步的回返筛选自动保留。

**已排除的捷径。** 保留原快捷映射和全部真实路径，但改为只取 $T^{2n}x=3^r+1$ 的单个末点。取 $k=r=3^m$，$n=400r^2$，这是一个允许的单位末点，且原像非空。由 fourth-fibre-decay，此表的比率至多 $32(\gamma^r+1/(400r))$，相对 $(4/5)^m$ 趋于零。这否定了只用末点所属带、字双射和非空性来处理任意筛选的打算。它不说明这个末点能通过回返筛选。反向把每个选定的有限圈族单独处理，标签数都有界，但上界可随族增长。

**还缺的工作。** 可以分解
$$
 R_m/A_m^2=\sum_{y,z}w_yw_z\sum_{i,u}p_y(i,u)p_z(i,u)
$$
并先估计主导末点对的重叠。$p_y$ 和 $w_y$ 沿用上一题定义。若有固定正整数 $C$，使每个 $L\ge1$ 的窗口 $[L,2L]$ 内均能找到一个 $m$，或 $A_m=0$，或存在整数 $b\ge1$ 使至多 $b$ 个标签承载总质量 $\delta$ 且 $\delta^2/b\ge(4/5)^m/C$，即足够。质量必须相对整张表。反证需让每个候选 $C$ 都在某个整窗失败，而且每张表都来自原映射的完整回返筛选。此前没有据此排除有限多个非平凡圈或逃逸。

### Lean 目标 · `Conjectures.Collatz.FourthWindowFloor`

```lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let U : ℕ → ℕ → ℕ := fun n x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) n; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let K : ℕ → ℕ → ℕ := fun n x => ((Finset.range n).filter (fun t => U t x % 2 = 1)).card; let J : ℕ → ℕ → ℕ × ℕ := fun n x => (K n x, U n (x % (2 ^ n))); let P : ℕ → ℕ → Prop := fun r x => 0 < x ∧ ∃ p : ℕ, 1 ≤ p ∧ p ≤ r ∧ U p x = x; let S : ℕ → Finset ℕ := fun m => let r : ℕ := 3 ^ m; let n : ℕ := 400 * r ^ 2; (I (2 * n)).filter (fun x => P r (U (2 * n + 2) x) ∧ ¬ P r (U (2 * n + 1) x)); let R : ℕ → ℕ := fun m => let n : ℕ := 400 * (3 ^ m) ^ 2; (((S m) ×ˢ (S m)).filter (fun w => J n w.1 = J n w.2)).card; ∃ C : ℕ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∃ m : ℕ, L ≤ m ∧ m ≤ 2 * L ∧ 4 ^ m * (S m).card ^ 2 ≤ C * 5 ^ m * R m)
```
