# Collatz · bridge

[补卷索引](../README.md) · [第三辑普通题](https://github.com/Esythium/goldbach-proofs/tree/d85e26421826c4ab355f571fb1e00c24cccb9165/research/proposals/collatz-round3)

## bridge-vanishing

**挑战 · 开放** · `L-collatz-bridge-vanishing`

### 所有真实首达弧的相位总权是否一致趋零

开放问题，真值未知。快捷步 T 偶时折半，奇时取 (3x+1)/2。对 h≥3 且 h≡3 模 4，取奇数 h<x<2h。令 xᵢ=Tⁱx，若 xₙ=h 且此前都大于 h，就记下 (x,n)，n≥1。取 n≤t 的全部记录。记 K 为 x₀ 到 xₙ 中奇数个数，I 为对这些奇数 y 求 ⌊8Kh/(3y)⌋ 的总和。给定非负整数值函数 a，设 Z=h(K ln3+I/(8Kh)−a(x) ln2)，权为 1/(1+16Z²)。是否对每个实数 ε>0 都有自然数 H，使每个这样的 h≥H、每个非负整数 t 和每个 a 的记录总权都不超过 ε？

Open problem. The truth value is unknown. Let T halve evens and send odd x to (3x+1)/2. For h≥3 congruent to 3 modulo 4, take odd h<x<2h. Write xᵢ=Tⁱx. Record (x,n) for n≥1 when xₙ=h and xᵢ>h for every i<n. Use all records with n≤t. Count odd entries from x₀ through xₙ as K and sum ⌊8Kh/(3y)⌋ over these odd entries y to get I. For any map a from nonnegative integers to nonnegative integers put Z=h(K ln3+I/(8Kh)−a(x) ln2) and assign weight 1/(1+16Z²). Is it true that for every real ε>0 there is a natural number H such that for every such h≥H, every nonnegative integer t and every a the total weight is at most ε?

### 研究提示

开放问题，真值未知。已知非零错位 J=(3h+1−2x)/4 的尾部可一致求和，先尝试对每个固定整数 J 排除任意高的末点。若全部排除，取 ε=1/2 还给出正周期点有界。要否定，只需证明某一个固定 J 在任意大 h 有合格首达。J 非零时这不直接否定周期点有界。小样本有正负 1 的实例，任意多位吻合也可伴随很大的错位。短时间排除仍需处理任意长回访。

Open problem with unknown truth value. The nonzero offsets J=(3h+1−2x)/4 have a uniformly summable tail. Try excluding arbitrarily high endpoints for each fixed integer J. Excluding all of them would also bound positive periodic points by taking ε=1/2. To refute, prove that one fixed J occurs at arbitrarily high endpoints. If J is nonzero this need not refute boundedness of periodic points. Small examples realize both signs of unit offset. Arbitrarily many matching low bits allow large offsets. Short-time exclusions still leave long first arrivals.

**开放，真值未知。** 尾界题说明，若对每个整数 $J$ 都存在一个高度上界（只约束该错位的合格记录），则给定 $\varepsilon>0$ 先取 $16/(49(R+1))\le\varepsilon$，再越过 $|J|\le R$ 的有限个上界即可。反之，若同一 $J$ 在无界末点上出现，取 $t=n$，$a$ 恒取 $n+1$，则
$$
 |Z|\le h|\ln(V/x)|+1/8\le2|J|+1/8,\quad V=(3h+1)/2.
$$
单项权有固定正下界，推翻命题。$J=0$ 这一层恰对应正周期点有界的问题，尚无办法由此层推及其余层。

实际 $9\to14\to7$ 有 $J=1$，$19\to29\to44\to22\to11$ 有 $J=-1$。某个有限高度的非零错位不能反驳命题。固定时间 $n$ 和错位 $J$ 时，把 $2x=3h+1-4J$ 代入所走奇偶字的仿射式 $2^nh=3^{K-1}x+c$，得
$(2^{n+1}-3^K)h=3^{K-1}(1-4J)+2c$，左系数非零。每字至多一个解，故无界族必须用无界时间。目前缺少对这些字共同的限制。

### Lean 目标 · `Conjectures.Collatz.BridgeVanishing`

```lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let Arc : ℕ → ℕ → ℕ → Prop := fun h x n => h < x ∧ x < 2 * h ∧ x % 2 = 1 ∧ 0 < n ∧ X n x = h ∧ ∀ i < n, h < X i x; let O : ℕ → ℕ → Finset ℕ := fun x n => (Finset.range (n + 1)).filter (fun i => X i x % 2 = 1); let F : ℕ → ℕ → ℕ → ℕ → ℝ := fun h x n b => let k := (O x n).card; let q := ∑ i ∈ O x n, (8 * k * h) / (3 * b * X i x); (k : ℝ) * Real.log 3 + (b : ℝ) * (q : ℝ) / (8 * (k : ℝ) * (h : ℝ)); let S : ℕ → ℕ → Finset (ℕ × ℕ) := fun h t => ((Finset.Ioo h (2 * h)).product (Finset.Icc 1 t)).filter (fun z => Arc h z.1 z.2); let W : ℕ → (ℕ → ℕ) → ℕ × ℕ → ℝ := fun h a z => 1 / (1 + 16 * ((h : ℝ) * (F h z.1 z.2 1 - (a z.1 : ℝ) * Real.log 2)) ^ 2); ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, ∀ h : ℕ, H ≤ h → 3 ≤ h → h % 4 = 3 → ∀ (t : ℕ) (a : ℕ → ℕ), (∑ z ∈ S h t, W h a z) ≤ ε)
```
