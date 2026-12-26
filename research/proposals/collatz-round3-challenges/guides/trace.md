# Collatz · trace

[补卷索引](../README.md) · [第三辑普通题](https://github.com/Esythium/goldbach-proofs/tree/d85e26421826c4ab355f571fb1e00c24cccb9165/research/proposals/collatz-round3)

## trace-sparse-shell

**挑战 · 开放** · `L-collatz-trace-sparse-shell`

### 平方根条异色边的统一倍数上界

开放问题，真值未知。快捷步 T 将偶数减半，奇数 x 送到 (3x+1)/2。取 V={3,…,6n+2}，E={x∈V | T(x)≤6n+2}。给 V 任意二元着色，2 固定为白色。H(n,r) 数恰有 r 个 x∈E 与 T(x) 不同色的着色。令 rₙ 为 √n 向下取整。是否存在统一的自然数 C，使每个自然数 L 都有整数 n≥L 满足 H(n,rₙ)≤C·2ⁿ·binom(5n,rₙ)？其中 binom 是二项式系数，通向 2 的边仍计入比较。

Open problem, truth unknown. Let T halve even inputs and send odd x to (3x+1)/2. Put V={3,…,6n+2} and E={x∈V | T(x)≤6n+2}. Color V with two colors and fix 2 as white. Let H(n,r) count colorings for which exactly r inputs x in E differ in color from T(x). Set rₙ=⌊√n⌋. Does one nonnegative integer C suffice so that for every integer L≥0 some n≥L satisfies H(n,rₙ)≤C·2ⁿ·binom(5n,rₙ)? The edge to 2 is tested. Here binom is the binomial coefficient.

### 研究提示

开放，真值未知。次线性层的整数门槛表明，本上界等价于 F₃。可先给定偶源边的失配位置，沿倍增链恢复颜色，再控制奇源边在剩余自由色位上同时满足的次数。中间四分之一至四分之三带已有纸笔上界，该递推的指数衰减在本层失去统一余量。交付任意大截断上的共同常数即可证明 F₃。反驳须对每个常数证明所有充分大截断均超界，这也将推翻 F₃。固定大小的试算或换边反例只检验方法，不能判定本题。

Open, truth unknown. The integer threshold for sublinear layers makes the bound equivalent to F₃. First fix disagreements at even sources, recover colors along doubling chains, then count simultaneous odd-source constraints on the remaining bits. The paper estimate for the middle half loses its uniform exponential margin here. One constant at arbitrarily large cutoffs proves F₃. Refutation requires exceeding each constant at every sufficiently large cutoff, also refuting F₃. Finite tests and altered edges only test methods.

开放，真值未知。取 $u_n=\lfloor\sqrt n\rfloor$，直接套用整数门槛即可得到与 F₃ 的双向归约。若有无穷多圈，则对任意给定常数，取足够多只完整圈的共同截断 j，该批不变集在每个充分大的 n 都强迫超界。任何有限批孤例仍与某个更大的常数相容。

一种直接计数的起点如下。先固定 $3n$ 条偶源边中哪些异色，沿 $2x\to x$ 逐条还原所有偶点，2 固定白色，剩下 $3n$ 个奇点自由。每个奇源 $2j+1$ 比较的是它自己的颜色与 $3j+2$ 的颜色，后者可沿上述链写作某个自由位或固定值再加上已知的翻转。此时仍缺对不同 j 的共同约束的统一估计。若把奇源约束误作独立，所得恰为 $B(n,r)$，这个假设已会漏掉整圈的偶性条件。中间带证明中 $\beta<\lambda$ 的一致性也无法继续使用，因为此处 $k_1\to1$。

### Lean 目标 · `Conjectures.Collatz.TraceSparseShell`

```lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → Finset ℕ := fun n => Finset.Icc 3 (6 * n + 2); let E : ℕ → Finset ℕ := fun n => (V n).filter (fun x => T x ≤ 6 * n + 2); let h : ℕ → Finset ℕ → ℕ := fun n s => ((E n).filter (fun x => ¬ (x ∈ s ↔ T x ∈ s))).card; let H : ℕ → ℕ → ℕ := fun n r => ((V n).powerset.filter (fun s => h n s = r)).card; let B : ℕ → ℕ → ℕ := fun n r => 2 ^ n * Nat.choose (5 * n) r; ∃ C : ℕ, ∀ L : ℕ, ∃ n : ℕ, L ≤ n ∧ H n (Nat.sqrt n) ≤ C * B n (Nat.sqrt n))
```
