# 大高度真弧的双素数中心命中会少于一半吗

[第四辑目录](../README.md) · **挑战 · 开放** · `L-collatz-arc-prime-pair-floor`

## 题面

开放问题。快捷步 T 偶时折半，奇时取 (3x+1)/2。取非负整数 s,t，D=2^s，D≤h<2D，h≥3 且模 4 余 3。C=(3h+1)/2。取所有奇数 h<x<2h，使某个正整数 m 满足 s≤m≤t，Tᵐx=h 且此前各项均不低于 h。允许回访。令 u=⌈s/25⌉。对 2^(11u)<p<q≤2^(12u) 的素数对，若存在同一个入选 x 使 x≡C 模 pq，称这对命中。N 数全部素数对，B 数命中对。是否存在整数 S≥0，使所有 s≥S、每个上述 h 和每个整数 t≥0 都有 2B<N？

Open problem. Let T halve evens and send odd x to (3x+1)/2. For integers s,t≥0 put D=2^s. Take D≤h<2D with h≥3 and h≡3 mod 4. Put C=(3h+1)/2. Select odd h<x<2h with Tᵐx=h for some positive integer m with s≤m≤t and no earlier term below h. Revisits are allowed. Set u=⌈s/25⌉. Count N prime pairs 2^(11u)<p<q≤2^(12u) and B pairs for which one selected x satisfies x≡C mod pq. Is there an integer S≥0 such that 2B<N for every s≥S, every eligible h and every t≥0?

## 研究提示

开放。参照双素数判据及已证 arc-minimum-support，先按同一 x 对应的两枚素因子整理命中，再尝试从真正到达 h 的后段找出大量空格。不同 x 分别命中 p,q 不能拼成一对。中心若入选则全表命中，其他起点的误命中由支撑界控制。证明最终严格少于一半将推出正周期点有界。反驳须在任意大 s 的某些 h,t 上达到半数，由判据推出无界。单层样本或只检查前缀不够。允许反例中的时限随高度层增大。

Open. Start from arc-minimum-support and the prime pair criterion. Group hits by the same x and seek empty cells using the path back to h. Separate hits by different starts cannot be combined. The center hits all pairs if selected. Other starts have a support bound. Eventual strict minority implies bounded positive periodic points. A refutation requires at least half the pairs for suitable h,t at arbitrarily large s and implies unboundedness. One layer or prefix evidence is insufficient.

## 开放端与已有归约

F₃ 为全体正周期点有共同上界。

[The prime pair reduction](arc-prime-pair-test.md) gives the proof on paper that eventual strict minority is equivalent to $F_3$. The missing estimate must exclude the center without assuming its absence. A uniform bound for time horizons chosen in advance need not handle all return times.

以 $h=4703$ 为例，$C=7055$，起点 $5147$ 与 $7721$ 和中心的差分别为 $-1908$ 与 $666$。前者被 53 整除，后者被 37 整除，各自都不被两者的乘积整除。这两条真实轨道共用后段。此例只演示联合条件，素数不在本题该层的指定带内，绝非本题反例。

本题取材于算术观测代数对循环字与真弧的研究。

## 分站已验收的相关成果

- [ArcMinimumSupport](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1afab6207c4d34475b73ecc7a671405880f26423/lean/Conjectures/Collatz/ArcMinimumSupport.lean) · @carl-joseph-lee · `L-collatz-arc-minimum-support`

## Lean 目标

`Conjectures.Collatz.ArcPrimePairFloor`

```lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2;
    let hOK : ℕ → ℕ → Prop := fun D h => D ≤ h ∧ h < 2 * D ∧ 3 ≤ h ∧ h % 4 = 3;
    let C : ℕ → ℕ := fun h => (3*h+1)/2;
    let X : ℕ → ℕ → ℕ → Finset ℕ := fun k h t =>
      (Finset.Ioo h (2*h)).filter (fun x => Odd x ∧ ∃ m : ℕ, 0 < m ∧ k ≤ m ∧ m ≤ t ∧
        T^[m] x = h ∧ ∀ i : ℕ, i ≤ m → h ≤ T^[i] x);
    
    let L : ℕ → Finset ℕ := fun s => (Finset.Ioc (2^(11*((s+24)/25))) (2^(12*((s+24)/25)))).filter Nat.Prime;
    let P : ℕ → Finset (ℕ × ℕ) := fun s => (L s ×ˢ L s).filter (fun z => z.1 < z.2);
    let B : ℕ → ℕ → ℕ → ℕ := fun s h t => ((P s).filter (fun z => ∃ x ∈ X s h t,
      x % (z.1*z.2) = C h % (z.1*z.2))).card;
    (∃ S : ℕ, ∀ s h t : ℕ, S ≤ s → hOK (2^s) h → 2 * B s h t < (P s).card))
```
