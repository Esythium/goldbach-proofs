# Collatz · balance

[补卷索引](../README.md) · [第三辑普通题](https://github.com/Esythium/goldbach-proofs/tree/d85e26421826c4ab355f571fb1e00c24cccb9165/research/proposals/collatz-round3)

## balance-extinction-count

**普通 · 计数判据** · `L-collatz-balance-extinction-count`

### 每行只查线性多个起点的归零判据

正整数上，偶数 x 取 c(x)=1、T(x)=x/2，奇数 x 取 c(x)=3、T(x)=(3x+1)/2。从 X₀=Y₀=x 出发，Xᵢ₊₁=T(Xᵢ)，Yᵢ₊₁=⌊c(Xᵢ)Yᵢ/2⌋。两列都读 X 的奇偶。记 Dₙ 为 1≤x≤n 中使 X₀,…,Xₙ 均不低于 x 且 Yₙ=0 的起点集。证明不预设 x≤n 时，仍由全段不低于正起点 x 及 Yₙ=0 推出 3x+1≤2n。再证所有充分大的 n 均有 Dₙ⊆Dₙ₊₁，并有常数 C 使所有非负整数 n 满足 |Dₙ|²⁰≤Cn¹⁹。最后证明全体正周期点有共同上界当且仅当存在固定自然数 B，在任意大的一些 n 上有 |Dₙ|≤B。

For positive x let c(x)=1 and T(x)=x/2 if x is even, and c(x)=3 and T(x)=(3x+1)/2 otherwise. Start X₀=Y₀=x and update Xᵢ₊₁=T(Xᵢ), Yᵢ₊₁=floor(c(Xᵢ)Yᵢ/2). Both sequences read parity from X. Let Dₙ consist of starts 1≤x≤n with Xᵢ≥x for 0≤i≤n and Yₙ=0. Even without imposing x≤n, show that staying at or above x up to day n and having Yₙ=0 imply 3x+1≤2n. Prove Dₙ⊆Dₙ₊₁ for all large n, and |Dₙ|²⁰≤Cn¹⁹ with an absolute constant C for all n≥0. Finally prove that all positive periodic points are bounded if and only if |Dₙ|≤B for some fixed B at arbitrarily large n.

### 研究提示

在奇步和偶步上分别估计归一化损失的增量。高处无重复段的总损失趋零，因此从足够高的起点进入 Dₙ 时必已出现重复。反向取每个圈的最低点，第二列只要仍为正，每绕行一周就至少减少一。要证等价及定量基线，无须证明行大小最终有界。

Bound relative loss separately on odd and even steps. On a high simple segment the total loss tends to zero, so membership from a large start forces a repeat. Conversely use a cycle minimum. Each lap decreases the second integer by at least one while positive. Prove the equivalence and quantitative bounds only. Uniform boundedness of the rows is open.

令 $u_i=1-Y_i/X_i$，由损失递推，若 $X_i$ 奇则 $u_{i+1}-u_i\le 2/(3x+1)$。若偶则增量至多 $1/(2X_{i+1})\le1/(2x)\le 2/(3x+1)$。由于 $u_0=0$ 而归零时 $u_n=1$，得到线性界。

取舍入损失估计中的门槛 $H_0$，加大到至少 2。若 $x\ge H_0$ 且 $x\in D_n$，这一段必有重复，否则 $x(X_n-Y_n)^{20}\le X_n^{20}$ 与 $Y_n=0$ 矛盾。重复后未来全在出现过的值中，故再不会低于 $x$，而第二列一直为零。对 $x<H_0$ 的有限多个例外，若未来曾低于起点，第一次低于起点后永远不再合格。若没有低于起点，则资格只会从无到有。这就给出最终的集合包含。
再取 $2^j\le x<2^{j+1}$。由于 $n\ge x\ge j$，前 $j$ 步也未低于 $x$。若其奇重为 $w$，则 $x\le T^jx\le3^w(x+2^j-1)/2^j<3\cdot3^w$，故 $4\cdot3^w>2^j$。每个长 $j$ 的字在这一带仍只对应一个起点，取 $z=12/7$、$r=(1+z)z^{-147/233}$。由 $3^{147}<2^{233}$ 得 $w>147j/233-2$。由 $19^{4660}<2^{4427}7^{1720}12^{2940}$ 得 $1<r<2^{19/20}$。用二项式展开对每个字赋权 $z^w$，每带至多 $z^2 r^j$ 个。累加至 $\lfloor\log_2 n\rfloor$ 得 $|D_n|\le C' n^{19/20}$，而 $D_0$ 为空。

若所有周期点至多 $M$，上面出现重复的段含周期点，故每个 $D_n$ 的起点都不超过 $\max(M,H_0)$。反过来，任取一个圈的最低点 $x$。设一周 $p$ 步，其中 $k$ 个奇输入。则 $3^k<2^p$，因为圈中必有奇步，故 $2^p x=3^k x+c$ 且 $c$ 为正整数。每转一周，$Y$ 至多变成原先的 $3^k/2^p$ 倍，在整数中只要尚正就严格减少。至多 $x$ 周后便归零，以后每一行都包含 $x$。若圈有无穷多，任取 $B+1$ 个圈，它们的最低点不同，在全部充分大的行内同时出现，矛盾。有限多个圈的全部点也有限。

### Lean 目标 · `Conjectures.Collatz.BalanceExtinctionCount`

```lean
by
  classical
  exact (let T : ℕ → ℕ := fun z => if z % 2 = 0 then z / 2 else (3*z+1)/2;
    let c : ℕ → ℕ := fun z => if z % 2 = 0 then 1 else 3;
    let X : ℕ → ℕ → ℕ := fun x i => T^[i] x;
    let Y : ℕ → ℕ → ℕ := fun x n => Nat.rec (motive := fun _ => ℕ) x (fun i u => c (X x i) * u / 2) n;
    let low : ℕ → ℕ → Prop := fun x n => ∀ i : ℕ, i ≤ n → x ≤ X x i;
    let D : ℕ → Finset ℕ := fun (n : ℕ) => @Finset.filter ℕ (fun (x : ℕ) => low x n ∧ Y x n = 0) (fun _ => Classical.propDecidable _) (Finset.Icc 1 n);
    (∀ x n : ℕ, 0 < x → low x n → Y x n = 0 → 3*x+1 ≤ 2*n) ∧
    (∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → D n ⊆ D (n+1)) ∧
    (∃ C : ℕ, ∀ n : ℕ, (D n).card ^ 20 ≤ C * n ^ 19) ∧
    ((∃ B : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → T^[p] x = x → x ≤ B) ↔ (∃ C : ℕ, ∀ L : ℕ, ∃ n : ℕ, L ≤ n ∧ (D n).card ≤ C)))
```

## balance-survival

**挑战 · 开放** · `L-collatz-balance-survival`

### 高处起点按真实奇偶驱动的第二整数永不归零

开放问题，真值未知。正整数上，偶数 x 取 c(x)=1、T(x)=x/2，奇数 x 取 c(x)=3、T(x)=(3x+1)/2。从 X₀=Y₀=x 出发，Xᵢ₊₁=T(Xᵢ)，Yᵢ₊₁=⌊c(Xᵢ)Yᵢ/2⌋。两列都读 X 的奇偶。记 Dₙ 为 1≤x≤n 中使 X₀,…,Xₙ 均不低于 x 且 Yₙ=0 的起点集。是否存在一个自然数 C，使所有非负整数 n 都满足 |Dₙ|≤C？

Open problem of unknown truth. For positive x let c(x)=1 and T(x)=x/2 if x is even, and c(x)=3 and T(x)=(3x+1)/2 otherwise. Start X₀=Y₀=x and update Xᵢ₊₁=T(Xᵢ), Yᵢ₊₁=floor(c(Xᵢ)Yᵢ/2). Both sequences read parity from X. Let Dₙ consist of starts 1≤x≤n with Xᵢ≥x for 0≤i≤n and Yₙ=0. Is there a natural number C such that |Dₙ|≤C for every n≥0?

### 研究提示

开放，真值未知。可以先研究相对损失的累积、二进制舍入残差与奇偶字的联合约束。只要所有真状态都不低于起点，而且第二列已经归零，就不能忽略真实重复产生的影响。统一行大小界与正周期点有界等价，找出行大小无界的真整数反例也足以反驳。

Open, truth unknown. Investigate accumulated relative loss and constraints between rounding errors and the true parity word. Membership requires every true state to stay above or at the start and the second integer to become zero. A uniform row bound is equivalent to bounded positive periodic points. Unbounded row counts would refute it.

归零计数判据给出最终集合包含和次线性计数估计，并将全行统一有界归约为 F₃，反向也成立。统一行大小界仍然开放。

### Lean 目标 · `Conjectures.Collatz.BalanceSurvival`

```lean
by
  classical
  exact (let T : ℕ → ℕ := fun z => if z % 2 = 0 then z / 2 else (3*z+1)/2;
    let c : ℕ → ℕ := fun z => if z % 2 = 0 then 1 else 3;
    let X : ℕ → ℕ → ℕ := fun x i => T^[i] x;
    let Y : ℕ → ℕ → ℕ := fun x n => Nat.rec (motive := fun _ => ℕ) x (fun i u => c (X x i) * u / 2) n;
    let low : ℕ → ℕ → Prop := fun x n => ∀ i : ℕ, i ≤ n → x ≤ X x i;
    let D : ℕ → Finset ℕ := fun (n : ℕ) => @Finset.filter ℕ (fun (x : ℕ) => low x n ∧ Y x n = 0) (fun _ => Classical.propDecidable _) (Finset.Icc 1 n);
    ∃ C : ℕ, ∀ n : ℕ, (D n).card ≤ C)
```

## balance-uniform-slack

**挑战 · 开放** · `L-collatz-balance-uniform-slack`

### 能否在所有有限截断上统一改进二分之一

开放问题，真值未知。正整数上，偶数 x 取 c(x)=1、T(x)=x/2，奇数 x 取 c(x)=3、T(x)=(3x+1)/2。是否存在有理数 0≤d<1/2，使每个非负整数 N 下，都能在 [1,N] 内选取有理数 v(x)≥x，每条两端在区间内的边同时满足 0≤2v(Tx)−c(x)v(x)≤d？不同 N 的赋值不要求兼容。

Open problem of unknown truth. For positive x let c(x)=1 and T(x)=x/2 if x is even, and c(x)=3 and T(x)=(3x+1)/2 otherwise. Is there a single rational 0≤d<1/2 such that for every integer N≥0 one can assign rational numbers v(x)≥x on [1,N] with 0≤2v(Tx)−c(x)v(x)≤d whenever both ends lie in the interval? Assignments for different N need not agree.

### 研究提示

开放，真值未知。取 v(x)=x+1/2 只能达到边界。先在有限图用内部圈的最高点写出最小容差，再问怎样不靠预先控制圈高取得统一余量。单个 N 上严格改进不够。证明或反驳这个统一界将分别证明或反驳正周期点有界。

Open, with truth unknown. The choice v(x)=x+1/2 attains the boundary. Identify the optimum for each finite graph from its highest internal cycle, then seek a uniform gap without assuming a bound on these cycles. Beating 1/2 separately for each N is insufficient. A proof or disproof settles boundedness of positive periodic points in the corresponding direction.

由有限容差公式，若存在这样的 $d$，把任一整圈装进足够大的截断就有 $x\le d/(1-2d)$。反之若所有正周期点不超过 $B$，取 $d=B/(2B+1)$ 即可。这里仅证明了等价。

每个固定 $N$ 取 $v(x)=N(2x+1)/(2N+1)$ 都能把残差降到 $N/(2N+1)$，但与边界的距离趋零。把 $v(x)=x+u(x)$ 代入。偶边残差为 $2u(Tx)-u(x)$，奇边为 $1+2u(Tx)-3u(x)$。若令 $u$ 为非负常数，则在同时含两种边的区间内，上界至少 $\max(u,1-u)\ge1/2$。因此只平移不能解决。反驳须对每个允许的 $d$ 找到某个不可行截断。

### Lean 目标 · `Conjectures.Collatz.BalanceUniformSlack`

```lean
by
  classical
  exact (let T : ℕ → ℕ := fun z => if z % 2 = 0 then z / 2 else (3*z+1)/2;
    let c : ℕ → ℕ := fun z => if z % 2 = 0 then 1 else 3;
    let ok : Finset ℕ → ℚ → Prop := fun S d =>
      ∃ v : ℕ → ℚ, (∀ x ∈ S, (x : ℚ) ≤ v x) ∧
        (∀ x ∈ S, T x ∈ S → 0 ≤ 2 * v (T x) - (c x : ℚ) * v x ∧ 2 * v (T x) - (c x : ℚ) * v x ≤ d);
    ∃ d : ℚ, 0 ≤ d ∧ d < 1/2 ∧ (∀ N : ℕ, ok (Finset.Icc 1 N) d))
```
