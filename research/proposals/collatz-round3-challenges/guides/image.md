# Collatz · image

[补卷索引](../README.md) · [第三辑普通题](https://github.com/Esythium/goldbach-proofs/tree/d85e26421826c4ab355f571fb1e00c24cccb9165/research/proposals/collatz-round3)

## image-lag-sparsity

**挑战 · 开放** · `L-collatz-image-lag-sparsity`

### 相邻相遇记录在固定日期平移下的稀疏变化

快捷映射 T 在偶数处减半，在奇数 x 处取 (3x+1)/2。对自然数 N 和正整数 D，逐格检查 1≤x≤N、0≤d<N。比较 T^(N+d)(x)=T^N(x+1) 和 T^(N+d+D)(x)=T^N(x+1) 两个等式。记 E(N,D) 为恰有一个等式成立的格数。开放问题，真值未知。是否存在固定 D>0，使对每个自然数 M 都有某个 N≥M 满足 E(N,D)⁶≤N⁷？推翻它需对每个 D 证明所有充分大 N 都超限。固定 D 的个别失败与有限验算均不足以判定。

Let T halve even integers and send odd x to (3x+1)/2. For a natural number N and a positive integer D, inspect 1≤x≤N and 0≤d<N. Let E(N,D) count cells where exactly one of the equalities T^(N+d)(x)=T^N(x+1) and T^(N+d+D)(x)=T^N(x+1) holds. This is an open question of unknown truth. Is there a fixed D>0 with E(N,D)⁶≤N⁷ for arbitrarily large N? Refutation requires eventual strict failure for every D. Isolated failures for a chosen D and finite computations are inconclusive.

### 研究提示

开放问题，真值未知。一行只相遇一次时至多贡献两格，可先分离多次相遇且间隔不整除 D 的行。若通用周期上界存在，取公倍数即得正解。反过来，未被 D 固定的圈能通过有时限的奇前驱在所有大规模制造超限。故这张表与 F₃ 等价，不能把该上界当作输入。固定 D 的有限试验、终止相邻对的首达差均不足。反证要对每个 D 给出此后逐规模的严格下界，单列反常子序列仍不够。

Open, with truth unknown. A row with one match contributes at most two cells. Isolate rows with recurring matches whose least gap does not divide D. A common bound on periods gives a positive answer by taking a common multiple. Conversely, a cycle not fixed by D forces excess at every large scale through odd predecessors with bounded travel times. The estimate is equivalent to F₃ and cannot assume that bound. Finite tests and first-hit differences of terminating neighbors do not settle it. Refutation needs an eventual strict lower bound for every shift, beyond a subsequence of anomalies.

真值未知。见 image-lag-census 的双向证明。首个匹配是单点，或者其后按右端点的最小周期等间隔匹配。把单点和周期整除 D 的行全部扣除，合计至多 $(D+2)N$。若存在最小周期不整除 D 的正圈，反向分支给 $pE(N,D)≥N(N/(128c))^{1/5}$ 对所有充分大 N 成立，其中 c 为所选圈的奇点，p 为周期。这说明待证处是独立约束多次真实匹配。检验 $N=1,4,8,32,128,512$ 时 D=2 的格数依次为 0,0,1,0,0,0。D=1 在 N=512 得 262144，故某一步长的大幅失败并不涉及其他步长。

### Lean 目标 · `Conjectures.Collatz.ImageLagSparsity`

```lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let Q : ℕ → ℕ → ℕ → Prop := fun N x d => V (N + d) x = V N (x + 1); let E : ℕ → ℕ → ℕ := fun N D => ∑ x ∈ Finset.Icc 1 N, ((Finset.range N).filter (fun d => ¬ (Q N x d ↔ Q N x (d + D)))).card; (∃ D : ℕ, 0 < D ∧ ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ E N D ^ 6 ≤ N ^ 7))
```
