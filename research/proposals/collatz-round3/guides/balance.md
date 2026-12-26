# 同步舍入与有限容差

[全辑索引](../README.md)

本页列出数学题面和研究提示。折叠的 Lean 部分是需要证明的命题类型。条件定理只证明显式前提下的结论。

- [局部线性不等式的最小容差识别圈峰](#balance-finite-defect)　等价定理
- [同步向下取整在任意无重复高段上的相对损失](#balance-rounding-loss)　数学推导

正整数上，偶数 x 取 c(x)=1、T(x)=x/2，奇数 x 取 c(x)=3、T(x)=(3x+1)/2。

## balance-finite-defect

**局部线性不等式的最小容差识别圈峰**　等价定理　[L-collatz-balance-finite-defect](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-balance-finite-defect)

正整数上，偶数 x 取 c(x)=1、T(x)=x/2，奇数 x 取 c(x)=3、T(x)=(3x+1)/2。给定任意有限正整数集 S 和非负有理数 d。证明以下两件事等价。其一，能给每个 x∈S 配有理数 v(x)≥x，使每条两端在 S 的边都满足 0≤2v(Tx)−c(x)v(x)≤d。其二，每个完全位于 S 内的周期上的每一点 x 都满足 x≤(2x+1)d。没有内含周期时第二项为空真。

<details><summary>English statement and starting points</summary>

For positive x let c(x)=1 and T(x)=x/2 if x is even, and c(x)=3 and T(x)=(3x+1)/2 otherwise. Given any finite set S of positive integers and rational d≥0, prove that the following are equivalent. There are rational labels v(x)≥x on S with 0≤2v(Tx)−c(x)v(x)≤d on every edge internal to S. Every point x on any cycle contained entirely in S satisfies x≤(2x+1)d. The second condition is vacuous if S contains no cycle.

Substitute 2x+1 and check that both parities give residual 1. Subtract d times this function and iterate the resulting inequalities along a cycle. For sufficiency assign labels on cycles and at exits first, then work backwards, keeping the lower bound on the residual. The least tolerance detects the highest cyclic point without needing the periods as input.

</details>

**如何着手**　先代入 2x+1，检查两种奇偶上的残差都等于 1。减去它的 d 倍，在圈上逐边相乘系数。反向给圈及出口赋值，按距圈或出口的步数逆推，别漏掉残差的下界。最小容差由最高的圈点决定，因而不必预先知道圈数或周期。

**纸面推导**

记 $b(x)=2x+1$。直接代入两种奇偶，得 $2b(Tx)-c(x)b(x)=1$。令 $w=v-db$，上界给 $2w(Tx)\le c(x)w(x)$。若 $x$ 在完全位于 $S$ 的圈上，返回步数为 $p$，期间有 $k$ 次奇输入，则 $2^pw(x)\le3^kw(x)$。一个正周期不可能全用偶步。展开迭代，每个奇步的加项为正，故 $2^px>3^kx$。因而 $w(x)\le0$，这证明必要性。

反过来，圈点上令 $v=db$，则 $v(x)\ge x$ 且残差为 $d$。出口点即 $T x\notin S$ 的点，令 $v(x)=x$。其余每点向前有限步必到一个已处理点，按最短距离递增赋值
$$v(x)=\max\{x,(2v(Tx)-d)/c(x)\}.$$
若取第二项，残差为 $d$。若取第一项，残差至多 $d$ 且至少 $2Tx-c(x)x\ge0$。所有值均有理，不同入边互不冲突。空集也可行。

若没有内含圈，最小容差为 0。否则设内含圈点的最大值为 $M$，最小容差恰为 $M/(2M+1)$，因为此比值严格递增。例如取 $S=\{1,2,4\}$，最小容差是 $2/5$，不由最大的顶点 4 决定。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun z => if z % 2 = 0 then z / 2 else (3*z+1)/2;
    let c : ℕ → ℕ := fun z => if z % 2 = 0 then 1 else 3;
    let ok : Finset ℕ → ℚ → Prop := fun S d =>
      ∃ v : ℕ → ℚ, (∀ x ∈ S, (x : ℚ) ≤ v x) ∧
        (∀ x ∈ S, T x ∈ S → 0 ≤ 2 * v (T x) - (c x : ℚ) * v x ∧ 2 * v (T x) - (c x : ℚ) * v x ≤ d);
    ∀ S : Finset ℕ, (∀ x ∈ S, 0 < x) → ∀ d : ℚ, 0 ≤ d →
      (ok S d ↔ (∀ x ∈ S, ∀ p : ℕ, 0 < p → T^[p] x = x → (∀ i : ℕ, i < p → T^[i] x ∈ S) →
        (x : ℚ) ≤ (2 * (x : ℚ) + 1) * d)))
~~~

</details>

## balance-rounding-loss

**同步向下取整在任意无重复高段上的相对损失**　数学推导　[L-collatz-balance-rounding-loss](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-balance-rounding-loss)

正整数上，偶数 x 取 c(x)=1、T(x)=x/2，奇数 x 取 c(x)=3、T(x)=(3x+1)/2。从 X₀=Y₀=x 出发，Xᵢ₊₁=T(Xᵢ)，Yᵢ₊₁=⌊c(Xᵢ)Yᵢ/2⌋。两列都读 X 的奇偶。证明存在统一自然数 H₀。任取整数 H≥H₀、正起点 x 和非负步数 n，若 X₀ 至 Xₙ 互异且都不低于 H，就有 Yₙ≤Xₙ 且 H(Xₙ−Yₙ)²⁰≤Xₙ²⁰。不限制段长和最高点。

<details><summary>English statement and starting points</summary>

For positive x let c(x)=1 and T(x)=x/2 if x is even, and c(x)=3 and T(x)=(3x+1)/2 otherwise. Start X₀=Y₀=x and update Xᵢ₊₁=T(Xᵢ), Yᵢ₊₁=floor(c(Xᵢ)Yᵢ/2). Both sequences read parity from X. Prove there exists a natural H₀ such that for all integers H≥H₀, x≥1 and n≥0, if X₀ through Xₙ are distinct and at least H, then Yₙ≤Xₙ and H(Xₙ−Yₙ)²⁰≤Xₙ²⁰. No bound on duration or peak is assumed.

Normalize by the true state X. Each increment of relative loss is at most the reciprocal of the next state. Count by parity words in dyadic ranges, allowing for the end of the segment. A strict gain over the exponent 19/20 absorbs the constant. This rules out extinction on high simple segments but does not apply to repeated laps.

</details>

**如何着手**　先按 X 的真实值归一化，单步相对损失的增量至多是新值的倒数。按二倍高度分组，每组用奇偶字加上末尾可能丢失的少量起点计数。注意指数必须严格优于 19/20 才能消去常数。结论排除了高处简单段内的归零，不能直接用于重复绕圈。

**纸面推导**

写 $e_i=X_i\bmod2$。始终有 $0\le Y_i\le X_i$，而 $D_i=X_i-Y_i$ 满足
$$2D_{i+1}=c(X_i)D_i+e_i+(Y_i\bmod 2).$$
因此 $D_{i+1}/X_{i+1}\le D_i/X_i+1/X_{i+1}$。右侧每步的加项不依赖 $Y_i$ 的具体奇偶。

这里给出所需倒数尾界。记 $M_j$ 数本段中不超过 $2^j$ 的点，取 $z=12/7$、$r=(1+z)z^{-147/233}$。整数比较 $3^{147}<2^{233}$、$7^{86}12^{147}<19^{233}$、$19^{4660}<2^{4427}7^{1720}12^{2940}$ 给出 $1<r<2^{19/20}$。对 $1\le u\le2^j$，前 $j$ 位奇偶字各出现一次。因为模 $2^i$ 的两个提升相差 $2^i$，前 $i$ 步奇偶相同，第 $i$ 步后相差一个 3 的幂，恰好翻转下一位。

记奇重为 $w$。满足 $4\cdot3^w>2^j$ 的输入因 $w+2>147j/233$，个数至多 $z^2 r^j$，这是把 $z^w$ 在所有字上求和后所得。对其余输入，展开各奇步的加项得到
$$2^j T^ju\le3^w(u+2^j-1)\le 2^{2j-1}.$$
对 $j\ge1$，除去段末至多 $j$ 个来不及前进 $j$ 步的位置，其余此类输入的像仍在段内且互异。故 $M_j\le M_{j-1}+j+z^2 r^j$，由 $M_0\le1$ 得 $M_j\le C r^j$。取 $h=\lfloor\log_2 H\rfloor$，
$$\sum_{i=0}^n\frac1{X_i}\le\sum_{j\ge h}2^{-j}M_{j+1}\le C'(r/2)^h=o(H^{-1/20}).$$
常数均与本段无关，故充分大 $H$ 时相对损失至多 $H^{-1/20}$。

实际还能显著缩小初值。任取 $0\le y\le x$ 作第二列初值时，直接对 $Y_i/X_i$ 作差同样给 $Y_i/X_i\ge y/x-\sum_{j=1}^i1/X_j$。例如充分大 $H$ 下取 $y=\lceil x H^{-1/20}\rceil$，整段仍不归零。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun z => if z % 2 = 0 then z / 2 else (3*z+1)/2;
    let c : ℕ → ℕ := fun z => if z % 2 = 0 then 1 else 3;
    let X : ℕ → ℕ → ℕ := fun x i => T^[i] x;
    let Y : ℕ → ℕ → ℕ := fun x n => Nat.rec (motive := fun _ => ℕ) x (fun i u => c (X x i) * u / 2) n;
    ∃ H₀ : ℕ, ∀ H x n : ℕ, H₀ ≤ H → 0 < x →
      Set.InjOn (X x) (Set.Iic n) → (∀ i : ℕ, i ≤ n → H ≤ X x i) →
      Y x n ≤ X x n ∧ H * (X x n - Y x n)^20 ≤ (X x n)^20)
~~~

</details>
