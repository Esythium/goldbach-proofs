# 一阶筛选漏掉素因子时的移位秩

[第四辑目录](../README.md) · **普通 · 附证明思路** · `L-collatz-integer-hidden-rank`

## 题面

取长度 n≥1、含 K≥1 个 1 的本原二进字 s，下标循环，最小循环周期为 n。令 D=2ⁿ−3ᴷ>0。从 i 开始读一周，每个 1 在相对位置 u（自 0 计）贡献 2ᵘ·3ʲ，其中 j 数其后该周剩余的 1。记总和为 Fᵢ。令 g=gcd(D,F₀)，wᵢ=Fᵢ/g。素数 p 整除 D/g，且模 p 时全体 wᵢ 的和以及每个平移 t 下对 sᵢ₊ₜ=1 的 wᵢ 之和都为零。令 r 为 w 全部循环移位在模 p 域上的秩，d 为 s 的全部循环移位加全一行的秩。证明 r+d≤n、r≥1、n≤2^(r−1)，且从不同日期开始的长 r−1 循环子字两两不同。

Take a binary word s of least cyclic period n≥1 with K≥1 ones and D=2ⁿ−3ᴷ>0. Read one lap from i. Each one at offset u from 0 contributes 2ᵘ·3ʲ with j the number of later ones in that lap. Let Fᵢ be the sum. Indices are cyclic. Put g=gcd(D,F₀) and wᵢ=Fᵢ/g. Let p be a prime divisor of D/g. Suppose the total of wᵢ and every sum of wᵢ over sᵢ₊ₜ=1 vanish modulo p. Over the field modulo p let r be the rank of all cyclic shifts of w and d that of all cyclic shifts of s together with the all-ones row. Prove r+d≤n, r≥1, n≤2^(r−1), and pairwise distinctness of the length r−1 cyclic blocks starting at different dates.

## 研究提示

用旋转分子递推先证明每个 wᵢ 模 p 非零，再把所有筛选和为零改写成两个移位空间互相正交。由首次线性相关得到 r 阶递推。若两日有相同的长 r−1 子字，则两段连续值成比例，递推会保留这个比例。请把秩上界与字分离下界一道证明。这为一阶筛选挑战提供可检验的排除条件。即便某个 p 满足必要条件，也不足以断定其余因子全都漏检。d 计标签和常数的生成空间维数。测试常数行对应未筛总和。模素数的秩不等于有理数上的秩。

Use rotation to show all wᵢ are nonzero modulo p, then obtain orthogonality of two shift spans. The first dependence gives a recurrence of order r. Matching blocks of length r−1 yield proportional value strings, a property the recurrence propagates. Prove both the rank constraint and separation of blocks. They provide exclusion tests for the single-tag challenge. A necessary condition for one p does not imply that all denominator factors escape detection.

## 纸面论证

由 $2F_{i+1}=3^{s_i}F_i+Ds_i$ 和 $D$ 与 6 互素，$g$ 是每个 $F_i$ 与 $D$ 的最大公因数。故 $p\ne2,3$，每个 $w_i$ 均模 $p$ 非零。设 $S$ 是循环移位。题设是 $w$ 与常数行、$S^t s$ 都正交。平移内积指标可知所有 $S^i w$ 也如此。坐标点积非退化，遂得 $r+d\le n$，且 $r\ge1$。

若某次移位由更早移位张成，继续平移可递推出全部后续行。因此前 $r$ 行独立，第 $r$ 次移位给出一个首项系数为一的 $r$ 阶递推。取相同的长 $r-1$ 循环子字。因
$$
 w_{i+1}/w_i=3^{s_i}/2\pmod p,
$$
从这两处开始的长 $r$ 数值向量成比例。沿同一递推，此比例永远保持。两种相邻比值不同，故全部后续位相同。本原性迫使首日相同。$r=1$ 时从空字出发亦成立。计数给 $n\le2^{r-1}$。

For the [length 465 control](../examples.md) at $p=5$, one finds $r=228$ and $d=228$. The orthogonal complement of the tag span has dimension 237. This sample meets the necessary conditions at that prime. Its other denominator factors remain detectable.

本题取材于算术观测代数对循环字与真弧的研究。

## 分站已验收的相关成果

- [IntegerRotation](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/01dd3f2084d79b465c6e717e38ff9d39de3093ba/lean/Conjectures/Collatz/IntegerRotation.lean) · @yubosun123 · `L-collatz-integer-rotation`

## Lean 目标

`Conjectures.Collatz.IntegerHiddenRank`

```lean
by
  classical
  exact ( let U : ℕ → Finset ℕ → ℕ → Finset ℕ := fun n s i => (Finset.range n).filter (fun j => (i + j) % n ∈ s); let F : ℕ → Finset ℕ → ℕ → ℕ := fun n s i => (U n s i).sum (fun t => 2 ^ t * 3 ^ ((U n s i).filter (fun j => t < j)).card); let D : ℕ → Finset ℕ → ℕ := fun n s => 2 ^ n - 3 ^ s.card; 
    let Good : ℕ → Finset ℕ → Prop := fun n s =>
      0 < n ∧ s ⊆ Finset.range n ∧ 0 < s.card ∧ 3 ^ s.card < 2 ^ n ∧
      ∀ h : ℕ, 0 < h → h < n → ∃ i : ℕ, i < n ∧ ¬ (i ∈ s ↔ (i+h) % n ∈ s);
    
    ∀ (n : ℕ) (s : Finset ℕ), Good n s →
      let g := Nat.gcd (D n s) (F n s 0);
      let w : ℕ → ℕ := fun i => F n s i / g;
      ∀ p : ℕ, ∀ hp : Nat.Prime p, p ∣ D n s / g →
      p ∣ (∑ i ∈ Finset.range n, w i) →
      (∀ t : ℕ, t < n → p ∣ (∑ i ∈ Finset.range n, if (i+t) % n ∈ s then w i else 0)) →
      letI : Fact (Nat.Prime p) := ⟨hp⟩;
      let row : Fin n → Fin n → ZMod p := fun t i => (w ((i.val + t.val) % n) : ZMod p);
      let tag : Fin n → Fin n → ZMod p := fun t i => if (i.val + t.val) % n ∈ s then 1 else 0;
      let r := Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range row));
      let d := Module.finrank (ZMod p) (Submodule.span (ZMod p) (insert (fun _ : Fin n => (1 : ZMod p)) (Set.range tag)));
      r + d ≤ n ∧ 1 ≤ r ∧ n ≤ 2 ^ (r-1) ∧
      ∀ i j : ℕ, i < n → j < n →
        (∀ a : ℕ, a < r-1 → ((i+a)%n ∈ s ↔ (j+a)%n ∈ s)) → i = j)
```
