# 从第三步起相邻相遇次数的总变差

[第四辑目录](../README.md) · **挑战 · 开放** · `L-collatz-image-variation-bound`

## 题面

开放问题。快捷步 T 偶时折半，奇时取 (3x+1)/2。对非负整数 N,d，记 A(N,d) 为 1 至 N 中满足 T^(3+d)(x)=T³(x+1) 的 x 数目。是否存在一个正整数 D，对所有非负整数 N,H，将 |A(N,d+D)−A(N,d)| 从 d=0 累加到 H−1，结果都不超过 (D+2)N？先合计起点再取绝对值。N=0 或 H=0 时允许空和。

Open problem. Let T halve evens and send odd x to (3x+1)/2. For nonnegative N,d count in A(N,d) the integers 1≤x≤N satisfying T^(3+d)(x)=T³(x+1). Does one positive integer D make the sum of |A(N,d+D)−A(N,d)| for d from 0 through H−1 at most (D+2)N for all nonnegative N,H? Take the absolute difference after aggregating starts. Allow empty sums.

## 研究提示

开放。站上 image-lag-variation 已证明这个上界等价于正周期点有界。先固定一个起点，分析其命中日期为空、单点或等差尾列的情形，再研究不同起点在取绝对值前的抵消。逐格失配的六次方界使用另一张随 N 移动的表。正解须让同一个 D 控制全部前缀及截断，这将证明正周期点有界。反驳要对每个 D 构造一对 N,H 超限，从而否定有界性。排掉若干给定 D 仍不足。参考日固定为第三步，不能让它随区间长度增加。

Open. image-lag-variation proves equivalence with bounded positive periodic points. For one start the hit dates are empty, a singleton or an arithmetic tail. Study cancellations across starts before taking absolute values. The sixth-power mismatch test uses a different table with moving reference time. A proof needs one D working for all prefixes and horizons and gives boundedness. Refute by defeating every D with a pair N,H, implying unboundedness. Ruling out finitely many lags is inconclusive.

## 开放端与已有归约

F₃ 为全体正周期点有共同上界。

The fixed reference time is 3, including when $N$ grows. For a fixed start, a second visit to the target forces all later visits at multiples of the first return period from the first hit. One can compare the variation on consecutive start prefixes to isolate a single contribution. It is not valid to commute absolute values with aggregation in the desired direction without an estimate.

与逐格异或计数的研究线不同，本题允许不同起点之间的抵消，要求对每一个截断成立。

取 $D=1,N=1,H=4$，计数随 $d=0,1,2,3,4$ 在 0 和 1 之间交替，变差为 4，大于 3。必须为所有截断选择一个合适的正步长。排除单个步长尚不能否定存在性。

## 分站已验收的相关成果

- [ImageLagVariation](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/94e412c71e818fb8aad75bc0bb92a26ef8c08953/lean/Conjectures/Collatz/ImageLagVariation.lean) · @hsy991008 · `L-collatz-image-lag-variation`

## Lean 目标

`Conjectures.Collatz.ImageVariationBound`

```lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let Q : ℕ → ℕ → Prop := fun x d => V (3 + d) x = V 3 (x + 1); let A : ℕ → ℕ → ℕ := fun N d => ((Finset.Icc 1 N).filter (fun x => Q x d)).card; (∃ D : ℕ, 0 < D ∧ ∀ N H : ℕ, (∑ d ∈ Finset.range H, Nat.dist (A N (d + D)) (A N d)) ≤ (D + 2) * N))
```
