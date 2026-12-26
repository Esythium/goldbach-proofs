# Collatz · basin_plus

[补卷索引](../README.md) · [第三辑普通题](https://github.com/Esythium/goldbach-proofs/tree/d85e26421826c4ab355f571fb1e00c24cccb9165/research/proposals/collatz-round3)

## basin-global-half

**挑战 · 开放** · `L-collatz-basin-global-half`

### 全体起点对的同日相遇率能否逼近一半

开放问题，真值未知。对正整数用快捷映射 T，偶数减半、奇数 n 取 (3n+1)/2。每个正整数 X 给出有序对 (x,y)，其中 x,y 都在 [1,X]。当存在非负整数 k 使 Tᵏx=Tᵏy 时计入一对，不同对可取不同 k，计入 x=y。是否对每个实数 ε>0 和自然数 N 都能找到正整数 X≥N，使计入的有序对至少有 (1/2−ε)X² 个？

Open problem of unknown truth. On positive integers use the shortcut T that halves evens and sends odd n to (3n+1)/2. Count ordered pairs (x,y) from [1,X] for which Tᵏx=Tᵏy for some nonnegative integer k. Different pairs may use different k. Include x=y. For every real ε>0 and natural number N, is there a positive integer X≥N with at least (1/2−ε)X² such pairs?

### 研究提示

开放问题，真值未知。利用相邻同步与固定目标正下密度，配套判据将此界与全体到 1 等价。可先在某个共同日期按末值分组，计算各组人数平方和，再寻找可延长日期和前缀的下界。只看距离为 o(X) 的邻近对，总数至多 o(X²)。若只证某个小于一半的固定正比例，仍可能遗漏整个反例分量。反驳需要一个固定 ε>0，使全部充分大 X 都达不到题中门槛。有限日的低计数不能排除之后的相遇。

Open problem of unknown truth. Adjacent synchronization and positive lower densities for fixed targets allow a criterion equating this bound with universal hitting of 1. At a common date group starts by endpoint and sum the squared group sizes. Seek lower bounds that persist as the date and prefix grow. Distances o(X) supply only o(X²) pairs. A single fixed proportion below one half can miss a whole component. A refutation needs a fixed ε>0 for which all sufficiently large X fail the threshold. Low counts at one finite date cannot rule out subsequent meetings.

开放，真值未知。对每个有限前缀，逐日的末值分组只能合并。最终相遇的每对都有一个最早相遇日期，有限多对的这些日期有公用上界。因此全体最终相遇对数等于某个有限日期的末值人数平方和，但未给出该日期的有效统一上界。若只看距离不超过 $D$ 的起点对，最多 $(2D+1)X$ 对。取 $D=o(X)$ 不足以覆盖所需比例。

前两题和相邻同步、固定奇单位正下密度的输入给出双向归约。已知平凡圈有两个相位，故即使全体到 1，也只应趋于一半。若全体正周期点仅有界而仍有另一个圈或永不重复的轨道，门槛会严格失效。仍缺少不先假定终圈分布的全体配对下界，亦未构造真实反例。

### Lean 目标 · `Conjectures.Collatz.BasinGlobalHalf`

```lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let S : ℕ → ℕ → Prop := fun x y => ∃ k : ℕ, Tn k x = Tn k y; let U : ℕ → ℕ → ℝ := fun x X => (cnt X (fun i => S x (i + 1)) : ℝ); let H : ℕ → ℝ := fun X => ∑ i ∈ Finset.range X, U (i + 1) X; (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ X : ℕ, 0 < X ∧ N ≤ X ∧ (1 / 2 - ε) * (X : ℝ) ^ 2 ≤ H X))
```
