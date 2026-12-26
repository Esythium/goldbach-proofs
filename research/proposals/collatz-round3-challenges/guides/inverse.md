# Collatz · inverse

[补卷索引](../README.md) · [第三辑普通题](https://github.com/Esythium/goldbach-proofs/tree/d85e26421826c4ab355f571fb1e00c24cccb9165/research/proposals/collatz-round3)

## inverse-window-sparsity

**挑战 · 开放** · `L-collatz-inverse-window-sparsity`

### 一段位长中能否找到处处稀疏的一天

开放问题，真值未知。在正整数上，快捷映射 T 对偶数减半，对奇数 x 取 (3x+1)/2。W(n,a) 计数 [2ⁿ,2ⁿ⁺¹) 与 [a,a+n) 交集中的整数 x，使 y=Tⁿx 满足 Tᵖy=y，其中 1≤p≤n 可随 x 变化。是否对每个充分大的自然数 k，都能找到一个整数 2^(7k)≤n≤2^(9k)，使每个非负整数 a 都有 W(n,a)⁵≤n？同一 k 的全部窗口必须共用一个 n。允许 y 在第 n 步以前已经出现。

Open problem of unknown truth. Use the shortcut map T on positive integers, halving evens and sending odd x to (3x+1)/2. Let W(n,a) count integers x in the intersection of [2ⁿ,2ⁿ⁺¹) and [a,a+n) for which y=Tⁿx satisfies Tᵖy=y for some 1≤p≤n depending on x. For every sufficiently large natural k, does some integer 2^(7k)≤n≤2^(9k) satisfy W(n,a)⁵≤n for every integer a≥0? All windows must use the same n for this k. Earlier visits to y are allowed.

### 研究提示

开放，真值未知。inverse-window-criterion 的双向归约表明，证明这个统一上界便能证明 F₃。可先按前 m 步奇输入数分层，m 为满足 2ᵐ≥n 的最小整数。任意固定上限内的这些层总共只占对数的固定次幂，余下应利用回返条件。已检查删去回返、只要求同一合格层末点的做法，inverse-compact-packet 会在整段产生反例。要否定原题，须证明任意大的某些 k 上每个允许的 n 都有违规窗口，这也会否定 F₃。控制平均窗口或固定末点仍缺少全窗结论。

Open and of unknown truth. The equivalence in inverse-window-criterion turns a proof of this uniform bound into a proof that positive periodic points are bounded. Start by sorting according to odd inputs in the first m steps, with m minimal such that 2ᵐ≥n. Every fixed cutoff leaves only a fixed power of log n below it. Use the return condition on the rest. Dropping return and keeping only a common endpoint in an admissible layer fails throughout the range by inverse-compact-packet. To refute the actual target and hence boundedness, prove that for arbitrarily large k every allowed n has a violating window. Averages or control for individual fixed endpoints still leave the uniform step open.

**开放，真值未知。** 两个方向由 inverse-window-criterion 的纸证衔接。若要从固定截止 $D$ 向上推进，可令 $m$ 为满足 $2^m\ge n$ 的最小整数。在任意长度 $n$ 窗中，前 $m$ 步奇输入数不超过 $D$ 的起点至多 $(m+1)^D$，这个局部结论无需周期性。因而对大 $n$，要处理的只是前缀已经有很多奇输入、且走满 $n$ 步后恰为短周期点的起点。

回返限制不能用单位末点或同步性取代。取 $y=3^k+1$，紧簇构造对整段每个 $n$ 都给出一个超额窗口，所有构造点甚至在 $7k$ 步后已经同步。不要求 $y$ 周期时这个例子有效，其本身没有提供所需的回返。相反，固定的有限周期点集，包括平凡圈，最多贡献对数的固定次幂。还没有能控制全部随 $n$ 增长的真实回返目标的估计。只要对任意大的一些 $k$，能在每个允许的 $n$ 找到一个真正超额窗口，就会否定命题和 $F_3$。一次有限违规或没有回返的同步簇都达不到这个要求。

### Lean 目标 · `Conjectures.Collatz.InverseWindowSparsity`

```lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let P : ℕ → ℕ → Prop := fun n y => 0 < y ∧ ∃ p : ℕ, 0 < p ∧ p ≤ n ∧ Tn p y = y; let W : ℕ → ℕ → ℕ := fun n a => ((I n).filter (fun x => a ≤ x ∧ x < a + n ∧ P n (Tn n x))).card; ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∃ n : ℕ, 2 ^ (7 * k) ≤ n ∧ n ≤ 2 ^ (9 * k) ∧ ∀ a : ℕ, (W n a) ^ 5 ≤ n)
```
