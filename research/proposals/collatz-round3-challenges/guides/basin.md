# Collatz · basin

[补卷索引](../README.md) · [第三辑普通题](https://github.com/Esythium/goldbach-proofs/tree/d85e26421826c4ab355f571fb1e00c24cccb9165/research/proposals/collatz-round3)

## basin-uniform-pairs

**挑战 · 开放** · `L-collatz-basin-uniform-pairs`

### 每个奇单位目标的访客中都有统一比例可以同日相遇吗

开放问题，真值未知。令快捷映射 T 在偶数处减半，奇数 n 变成 (3n+1)/2。给定不被 3 整除的正奇数 t，称 [1,X] 中最终访问 t 的正整数为访客，允许零步，人数为 F。E 数访客有序对 (x,y)，要求存在非负整数 k 使 Tᵏx=Tᵏy，包含 x=y。两次访问 t 的日期可以不同。是否存在同一实数 c>0，使每个这样的 t 对每个自然数 N 都能取 X≥max(N,t) 满足 E≥cF²？

Open problem of unknown truth. The shortcut T halves evens and sends odd n to (3n+1)/2. For a positive odd t coprime to three let F count positive integers in [1,X] eventually visiting t, allowing time zero. Let E count ordered pairs (x,y) of these visitors such that Tᵏx=Tᵏy for some nonnegative integer k, including x=y. Their visit times may differ. Is there one real c>0 such that for every such t and every natural N some integer X≥max(N,t) satisfies E≥cF²?

### 研究提示

开放问题，真值未知。先按首次到达 t 的步数分层，检查不同层之间能否同日相遇。已有固定目标正下密度和整段同步，配合首达方格均分及相遇率判据，统一正下界等价于全体最终周期且周期点有界，仍容许多个圈。对角线除以 F² 趋零，同时强求奇输入数相等也只能得零比例。只在 t=1 成功或常数随 t 衰减仍缺统一性。反驳须对每个 c>0 找出允许的 t 和 N，使以后所有 X≥max(N,t) 均不达标，这将否定上述合取和全体到达 1。

Open problem of unknown truth. Start with layers of first hitting times and count equal time meetings across distinct layers. Fixed target lower density and block synchronization feed the joint residue law and the pair criterion. A uniform bound is equivalent to eventual repetition for all starts together with bounded periodic points, still allowing multiple cycles. Diagonal pairs have vanishing share. Requiring equal odd counts also yields zero share. A bound for t=1 alone or constants tending to zero leaves uniformity open. A refutation needs, for every c>0, an admissible t and N with failure at every X≥max(N,t). It would refute the conjunction and universal hitting of one.

未知。前面三步的输入可由整段同步与固定奇单位正下密度给出，判据的两侧仍待解决。若发现一条从不重复的正轨道，沿它走到奇单位 $t$ 后，前述极限为 0。若有无界的正周期点，由 $x\le4^p$ 得最小周期无界，其奇单位代表的极限趋零。这两条路径任一成功都可反驳。单只非平凡圈仍可有正比例。

固定 $t$ 时对角线只占 $1/F$。若仅用长度为 $o(X)$ 的相邻区块内部配对，则至多 $o(X)F=o(F^2)$ 对。下节还排除任意间距上的强同步替代。余下要控制跨区块、允许不同奇输入数的真实相遇，尚无所需统一下界。

### Lean 目标 · `Conjectures.Collatz.BasinUniformPairs`

```lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let F : ℕ → ℕ → ℝ := fun t X => (cnt X (fun i => R (i + 1) t) : ℝ); let E : ℕ → ℕ → ℝ := fun t X => ∑ i ∈ Finset.range X, (cnt X (fun j => R (i + 1) t ∧ R (j + 1) t ∧ ∃ k : ℕ, Tn k (i + 1) = Tn k (j + 1)) : ℝ); let good : ℕ → Prop := fun t => 0 < t ∧ t % 2 = 1 ∧ t % 3 ≠ 0; (∃ c : ℝ, 0 < c ∧ ∀ t : ℕ, good t → ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧ t ≤ X ∧ c * (F t X) ^ 2 ≤ E t X))
```
