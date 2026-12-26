# Collatz · census

[补卷索引](../README.md) · [第三辑普通题](https://github.com/Esythium/goldbach-proofs/tree/d85e26421826c4ab355f571fb1e00c24cccb9165/research/proposals/collatz-round3)

## census-critical-bound

**挑战 · 开放** · `L-collatz-census-critical-bound`

### 求证首入对角计数的 20/19 临界上界

开放，真值未知。在正整数上，T 对偶数减半，奇数 x 取 (3x+1)/2。令 A(j,j) 数 [2ʲ,2ʲ⁺¹) 中在第 j+2 步首次进入周期至多 j 的圈的起点。是否对每个实数 ε>0，所有充分大的整数 j 都满足 ln 3·ln(1+A(j,j))≤(20/19+ε)(ln j)²？反驳须固定一个 ε>0 并给出无界多行的严格超界。

Open, with unknown truth value. On positive integers T halves even inputs and sends odd x to (3x+1)/2. Let A(j,j) count starts in [2ʲ,2ʲ⁺¹) whose first entry into a cycle of period at most j occurs at step j+2. For every real ε>0 do all sufficiently large integers j satisfy ln 3·ln(1+A(j,j))≤(20/19+ε)(ln j)²? Refutation requires a fixed ε>0 and strict violations at arbitrarily large j.

### 研究提示

本题开放，真值未知。已有等价定理把此界联系到正周期点整体有界。可先估第 j 行周期上限由 r−1 升到 r 新增的起点，再把 r 从 1 加到 j。固定层的准多项式、单个新圈或有限行的数值都不能解决对角一致性。正解应给出全体充分大行的界。反解要用同一个正余量在任意晚严格超界，因而需要无界的真实周期点。正解仍允许有限个额外圈。

Open, with unknown truth value. A proved equivalence relates this bound to boundedness of all positive periodic points. Estimate the increment in row j when the cap moves from r−1 to r, then sum over r from 1 to j. Fixed-layer quasipolynomials, a single new cycle and finite computations leave uniformity on the diagonal unresolved. A proof must cover all sufficiently large rows. Disproof needs strict violations by a fixed positive margin arbitrarily far out and thus unbounded genuine periodic points. A positive answer still permits finitely many extra cycles.

开放，真值未知。令 A(j,0)=0。Y_r 随 r 单调，所以
\[
 A(j,j)=\sum_{r=1}^{j}(A(j,r)-A(j,r-1)).
\]
差分只保留最小周期恰为 r 的首次入圈。可先在每个增量内按终点奇数层 k 用二项式系数和终点同余分解，再尝试对 r 汇总时节省。固定 r 时只有有限多个终点和层，固定层的准多项式成立，层数和周期却都依赖 r。在 r=j 的对角线上，这些估计不提供所需的统一界。即便猜测每个大 r 只出现一个新圈，某一个圈仍可能贡献过高的层，数量上界本身不够。

要反驳，需有同一个 ε>0，在任意晚仍有 j 严格超界。公开 scale-cutoff 已证这与正周期点无界等价。因此找到一个非平凡圈、某个超界行、只在符号模型内造出超界字族都不够。正解仅给 F₃，未排除有限多个额外圈或非周期逃逸。

### Lean 目标 · `Conjectures.Collatz.CensusCriticalBound`

```lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => (Tn a y : ℕ) = y)).card); let Y : ℕ → ℕ → Bool := fun r y : ℕ => P r (Tn 2 y) && !(P r (T y)); let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let A : ℕ → ℕ → ℕ := fun n r : ℕ => ((I n).filter (fun x => Y r (Tn n x) = true)).card; let Q : ℕ → ℝ := fun j => Real.log (1 + (A j j : ℝ)); (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j : ℕ, N ≤ j → Real.log 3 * Q j ≤ ((20 : ℝ) / 19 + ε) * (Real.log (j : ℝ)) ^ 2))
```

## census-sparse-bound

**挑战 · 开放** · `L-collatz-census-sparse-bound`

### 求证一个奇前缀上的 1/19 稀疏首入界

开放，真值未知。在自然数上，T 对偶数减半，对奇数取 (3x+1)/2。记 Iₙ=[2ⁿ,2ⁿ⁺¹)，Kₙ(x) 数前 n 个输入 x,…,Tⁿ⁻¹x 中的奇数，K₀=0。对 t≥2 取 J=9ᵗ，h=J−3ᵗ⁺¹。称 0≤b<2ʰ 合格，若 b 为奇数且 Kₕ(b)=t。令 R(t,b) 数 [2ᴶ,2ᴶ⁺¹) 中模 2ʰ 等于 b、在第 J+2 步首次进入周期至多 J 的正整数圈的起点。求证或推翻以下判断。对每个实数 ε>0，所有充分大的整数 u 都允许某个整数 t∈[u,2u] 和某个合格 b 使 ln(1+R(t,b))≤(1/19+ε)t² ln 3。反驳须固定一个 ε>0，在任意晚的一整段内每行每个合格前缀都严格超界。

Open, with unknown truth value. On natural numbers T halves even inputs and sends odd x to (3x+1)/2. Let Iₙ=[2ⁿ,2ⁿ⁺¹) and let Kₙ(x) count the odd inputs among the first n steps from x, including step zero when n>0. For t≥2 put J=9ᵗ and h=J−3ᵗ⁺¹. A residue 0≤b<2ʰ is eligible if it is odd and Kₕ(b)=t. Let R(t,b) count x in [2ᴶ,2ᴶ⁺¹) congruent to b modulo 2ʰ whose first entry into a positive cycle of period at most J is at step J+2. Prove or disprove the following assertion. For every real ε>0 and every sufficiently large integer u, some integer t in [u,2u] and some eligible b satisfy ln(1+R(t,b))≤(1/19+ε)t² ln 3. Refutation needs one fixed ε>0 and arbitrarily late intervals on which every eligible prefix at every row strictly exceeds the bound.

### 研究提示

本题开放，真值未知。前缀中已用 t 个奇位，先按余字奇位数拆计数，检查能否在同一个前缀同时压低多个高层。层的周期可能长过全部自由位置，固定参数的 Newton 主项没有给出所需上界。正解连同两行峰高桥可推出正周期点整体有界。反解要使某个固定正余量下任意晚的一整段都没有合格选择。一个大前缀或一个额外圈均不足。

Open, with unknown truth value. The prefix has already used t odd positions. Group by the remaining odd count and look for a single prefix that suppresses several high layers together. A layer period can exceed the entire free part, so a fixed-parameter Newton leading term gives no such bound. A proof and the two-row peak comparison would bound all positive periodic points. Refutation requires a fixed positive margin and arbitrarily late whole intervals with no successful choice. One large prefix or one extra cycle is insufficient.

开放，真值未知。逐行把 R(t,b) 按终点所在层 k 拆分，前缀已用 t 个奇位，故 k<t 无贡献，k=t 至多有一个全偶余字。对 k>t 还需在 3^{t+1} 个位置选 k−t 个奇位并满足终点同余。可先考察 k 接近 2t 时是否存在前缀能同时避开大部分真实周期终点，再控制更高层。只用层内单位均匀分布会漏掉周期筛选的关联。当 k≥t+2 时，完整周期 q_k≥2·3^{t+1} 已比整个余字长，固定层的最高项不能充当上界。

若能证明所需上界，由配对桥得 F₃。若要否定，须有 ε>0 和任意晚的区间 [u,2u]，使其中每个 t 和每个合格 b 都严格超界。单个异常前缀、有限范围枚举或任意伪终点不成立。由配对桥，否定等价于存在无界正周期点。没有使用 F₃ 假设来证明本题。

### Lean 目标 · `Conjectures.Collatz.CensusSparseBound`

```lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); let K : ℕ → ℕ → ℕ := fun n x => (W n x).card; let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => (Tn a y : ℕ) = y)).card); let Y : ℕ → ℕ → Bool := fun r y : ℕ => P r (Tn 2 y) && !(P r (T y)); let C : ℕ → ℕ → ℕ → ℕ → ℕ := fun n h b r => ((I n).filter (fun x => x % (2 ^ h) = b ∧ Y r (Tn n x) = true)).card; let J : ℕ → ℕ := fun t => 9 ^ t; let h : ℕ → ℕ := fun t => J t - 3 ^ (t + 1); let V : ℕ → ℕ → Prop := fun t b => b < 2 ^ (h t) ∧ b % 2 = 1 ∧ K (h t) b = t; let R : ℕ → ℕ → ℕ := fun t b => C (J t) (h t) b (J t); (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ u : ℕ, N ≤ u → ∃ t b : ℕ, u ≤ t ∧ t ≤ 2 * u ∧ V t b ∧ Real.log (1 + (R t b : ℝ)) ≤ ((1 : ℝ) / 19 + ε) * (t : ℝ) ^ 2 * Real.log 3))
```
