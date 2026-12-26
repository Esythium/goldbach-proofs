# 对数阶奇偶标签读数恢复整个分母

[第四辑目录](../README.md) · **普通 · 附证明思路** · `L-collatz-integer-tag-recovery`

## 题面

取长度 n≥1、含 K≥1 个 1 的本原二进字 s，下标循环，最小循环周期为 n。令 D=2ⁿ−3ᴷ>0。从 i 开始读一周，每个 1 在相对位置 u（自 0 计）贡献 2ᵘ·3ʲ，其中 j 数其后该周剩余的 1。记总和为 Fᵢ。对位移集 J⊆{0,…,n−1}，B(J) 合计所有满足每个 t∈J 均有 sᵢ₊ₜ=1 的 Fᵢ。允许空集。令 k=⌊log₂n⌋。证明任意整数 b≥0 下，D 整除所有 |J|≤k 的 bB(J) 当且仅当 D 整除 bF₀。再证对偶数减半、奇数取 (3x+1)/2 的快捷步，正周期点有共同上界当且仅当所有充分长的合格字均有 |J|≤k 使 D 不整除 B(J)。

Take a binary word s of least cyclic period n≥1 with K≥1 ones and D=2ⁿ−3ᴷ>0. Read one lap from i. Each one at offset u from 0 contributes 2ᵘ·3ʲ with j the number of later ones in that lap. Let Fᵢ be the sum. Indices are cyclic. For J⊆{0,…,n−1} sum Fᵢ over i with sᵢ₊ₜ=1 for every t∈J, obtaining B(J). Include the empty set. For k=⌊log₂n⌋ and each integer b≥0 prove that D divides bB(J) for all |J|≤k iff D divides bF₀. Prove also that positive periodic points of T are bounded iff every sufficiently long eligible word has some |J|≤k with D not dividing B(J). Let T halve evens and send odd x to (3x+1)/2.

## 研究提示

先用 integer-rotation 的旋转分子关系核对一周各点的最简分母相同。若尚有两个日期，用一枚平移标签将候选日期分开并保留较小非空侧。零侧可展开成常数与正标签的差，检查阶数及空乘积。请证明任意倍数的整除等价和充分长条件的双向归约。它们说明需要多少阶才能恢复分母，未证明所有长字都能暴露非整性。只检验 b=1 不足以证明恢复分母的全部素幂。可以先对长度为 11 的样例检查选择过程。整除条件对所有乘数同时成立。

Use the rotation equations of integer-rotation to compare reduced denominators. Separate two surviving dates with a shifted bit and keep the smaller nonempty part. Expand a zero label as one minus a positive label. Control the order and keep the empty product. Prove the equivalence for every multiplier and both directions of the long-word criterion. This determines a sufficient order for recovery. It does not exclude all long integer cycles. The case b=1 alone does not recover prime powers.

## 纸面论证

令 $y_i=F_i/D$。展开一周给唯一正有理解 $2y_{i+1}=3^{s_i}y_i+s_i$。因 $\gcd(D,6)=1$，有 $2F_{i+1}\equiv3^{s_i}F_i\bmod D$，所以各日与 $D$ 的最大公因数相同。若 $D\mid bF_0$，任一 $bB(J)$ 均被整除。

反向在候选日期集内取两个不同元素。由本原性，二者在某个共同位移的位不同。用该位将候选集分开，留下较小非空侧。候选数每次至多减半，至多 $\lfloor\log_2 n\rfloor$ 次便可隔离一日。沿选择路径取标签 $s_{i+t}$ 或 $1-s_{i+t}$ 的乘积，展开为预算内的正标签单项式的整线性组合，包括可能的空积。于是 $D$ 整除该单日的 $bF_i$，从而整除 $bF_0$。首次分割无须预先指定要保留哪一天。

当 $b=1$，全读数整除等价于整圈为整数。模 2 的方程迫使分支正是整数奇偶。若有重复状态，之后的字也重复，与本原性矛盾。反过来，正整数圈必有奇步，展开给 $D>0$。若最短一周的字是短字重复，则按短字的仿射变换重复后回返。该正斜率仿射变换的一次迭代就应固定此点，否则沿迭代严格单调。故整数本原圈与合格整字按旋转对应。有限长度只有有限多个字，而有界的正周期点只给有限多个本原圈。

This logarithmic recovery criterion is the FC1 observation. Its unresolved side concerns all sufficiently long words **without assuming** a nonintegral orbit. [The single-tag challenge](integer-single-tag.md) examines whether order one suffices for detection when nonintegrality is already known.

本题取材于算术观测代数对循环字与真弧的研究。

## 分站已验收的相关成果

- [IntegerRotation](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/01dd3f2084d79b465c6e717e38ff9d39de3093ba/lean/Conjectures/Collatz/IntegerRotation.lean) · @yubosun123 · `L-collatz-integer-rotation`

## Lean 目标

`Conjectures.Collatz.IntegerTagRecovery`

```lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let U : ℕ → Finset ℕ → ℕ → Finset ℕ := fun n s i => (Finset.range n).filter (fun j => (i + j) % n ∈ s); let F : ℕ → Finset ℕ → ℕ → ℕ := fun n s i => (U n s i).sum (fun t => 2 ^ t * 3 ^ ((U n s i).filter (fun j => t < j)).card); let D : ℕ → Finset ℕ → ℕ := fun n s => 2 ^ n - 3 ^ s.card; 
    let Good : ℕ → Finset ℕ → Prop := fun n s =>
      0 < n ∧ s ⊆ Finset.range n ∧ 0 < s.card ∧ 3 ^ s.card < 2 ^ n ∧
      ∀ h : ℕ, 0 < h → h < n → ∃ i : ℕ, i < n ∧ ¬ (i ∈ s ↔ (i+h) % n ∈ s);
    
    let B : ℕ → Finset ℕ → Finset ℕ → ℕ := fun n s J =>
      ∑ i ∈ Finset.range n, if ∀ t ∈ J, (i+t) % n ∈ s then F n s i else 0;
    let Test : ℕ → Finset ℕ → ℕ → ℕ → Prop := fun n s k b =>
      ∀ J : Finset ℕ, J ⊆ Finset.range n → J.card ≤ k → D n s ∣ b * B n s J;
    
    (∀ (n : ℕ) (s : Finset ℕ) (b : ℕ), Good n s →
      (Test n s (Nat.log 2 n) b ↔ D n s ∣ b * F n s 0)) ∧
    ((∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → T^[p] x = x → x ≤ M) ↔ (∃ N : ℕ, ∀ (n : ℕ) (s : Finset ℕ), N ≤ n → Good n s → ¬ Test n s (Nat.log 2 n) 1)))
```
