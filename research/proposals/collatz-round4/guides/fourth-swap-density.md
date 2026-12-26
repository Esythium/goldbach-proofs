# 两次前缀交换共同保留首入的比例

[第四辑目录](../README.md) · **挑战 · 开放** · `L-collatz-fourth-swap-density`

## 题面

开放问题。快捷步 T 偶时折半，奇时取 (3x+1)/2。对整数 r≥1，Pᵣ 为 1 至 r 步内可回返的正整数集。取 [2^(2n),2^(2n+1)) 中的整数，使第 2n+2 步在 Pᵣ 而第 2n+1 步不在。A 数这些入选者。对每个有序入选对，交换前 n 个输入的奇偶字，各自保留接下来的 n 位。E 数两份新字都能由入选者实现的对，含对角。是否有固定实数 c>0，使每个 r≥1、每个整数 N≥0 都有某个 n≥N 满足 E≥cA²？

Open problem. Let T halve evens and send odd x to (3x+1)/2. For r≥1 let Pᵣ contain positive integers returning in 1 through r steps. Select integers in [2^(2n),2^(2n+1)) lying in Pᵣ at time 2n+2 but outside at time 2n+1. Let A be their count. In an ordered pair of selected starts exchange the first n input parities, retaining the next n on each side. Count in E those pairs for which both new words occur among selected starts, including diagonal pairs. Does one real c>0 work for every r≥1 and N≥0 with E≥cA² at some integer n≥N?

## 研究提示

开放。已有 fourth-cap-collapse 证明该条件等价于正周期点有界。先把入选字按前后两段列成零一矩阵，计算全为一的有序矩形，允许重复行列。相同标签给部分矩形，稀疏窗口的一次碰撞不保证这里对每个 r 的共同下界。空表自动通过。正解须给出与 r 无关的比例。反驳须对每个 c>0 找到某个 r，使此后所有充分大 n 均失败，届时正周期点无界。固定 r 的有限采样只能检验矩形计数。相同的 c 必须适用于所有回返上限。

Open. fourth-cap-collapse proves equivalence with bounded positive periodic points. Form the incidence matrix of the two parity blocks and count ordered all-one rectangles with repetitions. Equal labels supply some rectangles. A collision on one scale gives no bound uniform in r. Empty tables pass. A proof needs one proportion for all r. To refute, for each c>0 find an r with failure for every sufficiently large n, implying unbounded periodic points. Finite checks only test the count.

## 开放端与已有归约

F₃ 为全体正周期点有共同上界。

Use one row for each prefix and one column for each suffix. A length $2n$ parity word determines one residue class modulo $2^{2n}$, hence has one representative in the required half-open interval. If $d(u,v)$ counts common selected suffixes for two prefixes $u,v$, then $E=\sum_{u,v}d(u,v)^2$. The two new words must both be selected for the same pair. The quantifier order is $\exists c>0\ \forall r\ge1\ \forall N\ \exists n\ge N$. The verified theorem below supplies the equivalence, leaving the uniform estimate open.

旧的标签碰撞挑战指定了 $r$ 和 $n$ 之间的关系。这里先固定回返上限，再允许沿无界尺度取子列，交换成功不要求两个标签相同。

## 分站已验收的相关成果

- [FourthCapCollapse](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/2abd3470a3dbd74cbd9f83fed74b4f75f48d2c1a/lean/Conjectures/Collatz/FourthCapCollapse.lean) · @wcwishson · `L-collatz-fourth-cap-collapse`

## Lean 目标

`Conjectures.Collatz.FourthSwapDensity`

```lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let U : ℕ → ℕ → ℕ := fun n x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) n; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let Mix : ℕ → ℕ → ℕ → ℕ → Prop := fun n x y z =>
  (∀ j : ℕ, j < n → U j z % 2 = U j x % 2) ∧
  (∀ j : ℕ, j < n → U (n+j) z % 2 = U (n+j) y % 2)
let E : ℕ → Finset ℕ → ℕ := fun n S =>
  ((S ×ˢ S).filter (fun p => (∃ z ∈ S, Mix n p.1 p.2 z) ∧ (∃ z ∈ S, Mix n p.2 p.1 z))).card
let P : ℕ → ℕ → Prop := fun r x => 0 < x ∧ ∃ p : ℕ, 1 ≤ p ∧ p ≤ r ∧ U p x = x
let S : ℕ → ℕ → Finset ℕ := fun r n => (I (2*n)).filter (fun x => P r (U (2*n+2) x) ∧ ¬ P r (U (2*n+1) x))
(∃ c : ℝ, 0 < c ∧ ∀ r N : ℕ, 1 ≤ r → ∃ n : ℕ, N ≤ n ∧ c * ((S r n).card : ℝ)^2 ≤ (E n (S r n) : ℝ)))
```
