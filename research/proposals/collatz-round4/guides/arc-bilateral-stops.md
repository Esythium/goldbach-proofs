# 同一奇数中心的双向变长窗口

[第四辑目录](../README.md) · **普通 · 附证明思路** · `L-collatz-arc-bilateral-stops`

## 题面

奇数步从正奇数 y 到正奇数 z，满足 2ᵃz=3y+1，限 a=1 或 2。给非负整数 r≤R、s≤S 和有限字对集 B。每对 (u,v) 由 1、2 组成，长度分别在 [r,R]、[s,S]。不同字对中至少有一侧的两个字互不为前缀。以同一正奇数为中心，过去按最近一步起向后追读 u，未来顺读 v，允许空字和回访。令 M=3ᴿ·2^(2S)。证明区间 [0,2M) 内可实现 B 中至少一对的奇数个数等于 MP，其中 P 为各对 3^(−|u|)·2^(−v 各位之和) 的总和，并且 P≤(2/3)ʳ(3/4)ˢ。

On positive odds an edge y to z satisfies 2ᵃz=3y+1 with a=1 or 2. Fix nonnegative r≤R and s≤S. Let B be a finite set of word pairs (u,v) on 1,2 of respective lengths in [r,R] and [s,S]. Distinct pairs are prefix-incomparable on at least one side. At one odd center read u into the past, nearest edge first, and v forward. Allow empty words and revisits. Put M=3ᴿ·2^(2S). Prove that MP odd centers in [0,2M) realize some pair, where P sums 3^(−length of u) times 2^(−sum of v) over B, and prove P≤(2/3)ʳ(3/4)ˢ.

## 研究提示

从一步逆式 (2ᵃz−1)/3 开始，指定过去字逐位提升模 3 的幂。未来字按精确二进赋值决定一个奇余类。结合已证 arc-mixed-replay 的重放思路，以中国剩余定理把两边接在同一中心。再证不同停止字对的事件互斥，统一截短得上界。请同时证明精确权和最短长度界。此前两道窗口高度猜想已有反例，这里给两端继续延长的基准。若附加最低点、高度或闭合，精确等式通常不再成立。仅定长字对的计数也不足以完成此题。

Begin with (2ᵃz−1)/3 and lift the specified past modulo powers of 3. The future fixes an odd residue modulo a power of 2. Following the replay method of arc-mixed-replay, apply the Chinese remainder theorem at the same center. Prove disjointness for variable stops and truncate to the minimum lengths. Deliver both the exact weight and its bound. Two window height conjectures were refuted. This tests continuation in both directions. Imposing a minimum, a height cap or closure generally loses the equality.

## 纸面论证

Fix a pair with $a=|u|$, $b=\sum v$. Going into the past, each step adds one power of 3 to the denominator of the inverse affine expression. After $j$ prescribed steps, changing the center by $3^j$ changes its formal inverse by a power of two. Thus exactly one of the three lifts works modulo $3^{j+1}$. Once the positive odd center is chosen by the combined congruences, each integral predecessor is positive and odd. Conversely each prescribed future letter $e$ lifts a target odd class modulo $2^k$ to the unique input class satisfying $3y+1\equiv 2^e z\bmod 2^{k+e}$. Start with the odd class modulo 2 and work backwards. This forces every valuation exactly.

由中国剩余定理，每对字对应模 $3^a2^{1+b}$ 的唯一奇数类。因此在规定区间恰占奇数的 $3^{-a}2^{-b}$。往未来由赋值唯一，往过去因 $2^1,2^2$ 模 3 不同，至多一个字母能整除。两对若能同现，两侧短字都必为相应长字的前缀，与前缀条件矛盾。

截短到 $r,s$ 后，所有允许事件都落在全部定长事件的并中。其相对奇数密度为 $2^r3^{-r}(1/2+1/4)^s$。空字情形沿用空积 1。若某一侧按远端而非最近端开始读，必须先翻转该侧再检验前缀条件。

[前向反例](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/297d1176e803d14aa90316e7847ab89e360b5b6c/lean/Conjectures/Cuts/Refute64272b918dcafa209b1eaed1.lean)和[双向反例](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a4684e317550a40f279b2c1bf10697268d5c6593/lean/Conjectures/Cuts/Refutea1d2cc32b6d3cdd5defeaf14.lean)均由 @dsyfb437 提供。从两例右端续走，分别在第 3 步、第 5 步遇到赋值 4、3。这些具体窗口无法来自所有赋值均为 1、2 的闭合圈。

## 分站已验收的相关成果

- [ArcMixedReplay](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f2b93bbdb1fb5649a0d0b6a09bc84ff51d34de4a/lean/Conjectures/Collatz/ArcMixedReplay.lean) · @zsyty · `L-collatz-arc-mixed-replay`
- [ArcIndexSaturation](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/d8880d5dcc03d691df76b0466c4bcbd06db80894/lean/Conjectures/Collatz/ArcIndexSaturation.lean) · @sheyujiang · `L-collatz-arc-index-saturation`

## Lean 目标

`Conjectures.Collatz.ArcBilateralStops`

```lean
by
  classical
  exact (let ok : List ℕ → Prop := fun w => ∀ a ∈ w, a = 1 ∨ a = 2;
    let pre : List ℕ → List ℕ → Prop := fun v w => ∃ u : List ℕ, w = v ++ u;
    let comp : List ℕ → List ℕ → Prop := fun v w => pre v w ∨ pre w v;
    let hit : ℕ → List ℕ × List ℕ → Prop := fun x z =>
      ∃ p q : ℕ → ℕ, p 0 = x ∧ q 0 = x ∧
      (∀ i : ℕ, i ≤ z.1.length → Odd (p i)) ∧ (∀ i : ℕ, i ≤ z.2.length → Odd (q i)) ∧
      (∀ i : ℕ, i < z.1.length → 2 ^ (z.1.getD i 0) * p i = 3 * p (i+1) + 1) ∧
      (∀ i : ℕ, i < z.2.length → 2 ^ (z.2.getD i 0) * q (i+1) = 3 * q i + 1);
    ∀ (r s R S : ℕ) (B : Finset (List ℕ × List ℕ)),
      r ≤ R → s ≤ S →
      (∀ z ∈ B, ok z.1 ∧ ok z.2 ∧ r ≤ z.1.length ∧ z.1.length ≤ R ∧ s ≤ z.2.length ∧ z.2.length ≤ S) →
      (∀ z ∈ B, ∀ w ∈ B, comp z.1 w.1 → comp z.2 w.2 → z = w) →
      let M : ℕ := 3 ^ R * 2 ^ (2*S);
      let X := (Finset.range (2*M)).filter (fun x => Odd x ∧ ∃ z ∈ B, hit x z);
      let P : ℚ := ∑ z ∈ B, 1 / ((3 : ℚ) ^ z.1.length * 2 ^ z.2.sum);
      (X.card : ℚ) = M * P ∧ P ≤ ((2 : ℚ)/3) ^ r * ((3 : ℚ)/4) ^ s)
```
