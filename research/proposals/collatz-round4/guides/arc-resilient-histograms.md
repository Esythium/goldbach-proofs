# 余类表有未知整表错误时恢复真弧中心

[第四辑目录](../README.md) · **普通 · 附证明思路** · `L-collatz-arc-resilient-histograms`

## 题面

快捷步 T 偶时折半，奇时取 (3x+1)/2。给非负整数 s，D=2ˢ，v=⌈s/4⌉，R=2·2^(2v)。用 2ᵛ<p<q≤(s+1)³·2ᵛ 的所有素数对，共 N 对。对 0≤i<2D 上的有理权 f，每对报告按 i 模 pq 的所有余类权和。证明最终 N>(s+1)²R，且任取超过 R 张正确表可用与 f 无关的有理线性式恢复每项。再证存在统一读出函数，在 e 张表有错且 2e+R<N 时恢复全部权，并满足以下等价。取 D≤h<2D，h≥3 且模 4 余 3，t 为非负整数。权为奇数 h<x=h+i<2h 在某个正步数 s≤m≤t 命中 h 且此前不低于 h 的指示。正周期点有界当且仅当充分大 s 的所有这些 h,t 及准许出错的报告在 i=(3h+1)/2−h 的读出都小于 1/2。

Let T halve evens and send odd x to (3x+1)/2. For s≥0 set D=2ˢ, v=⌈s/4⌉, R=2·2^(2v). Use N prime pairs 2ᵛ<p<q≤(s+1)³·2ᵛ. Report rational weights on 0≤i<2D summed by residue modulo pq. Prove eventually N>(s+1)²R and rational linear recovery from any more than R exact tables. Find a common readout recovering all weights with e wrong tables if 2e+R<N. For D≤h<2D with h≥3 and h≡3 mod 4, mark odd h<x=h+i<2h hitting h at some positive time m with s≤m≤t without going below h. Prove positive periodic points bounded iff eventually in s the readout at (3h+1)/2−h is below 1/2 for every such h, integer t≥0 and allowed report.

## 研究提示

先核对主站余类折叠与分圆次数界，比较两份权之差在本原单位根上的零点数。足量完好表给线性左逆，未知损坏位置时改看所有可能解释的共同好表。坏表可任意改写，不要求读出函数线性。需同时给出素数对数量、确定完好子集时的系数、位置未知时的恢复保证及真弧闭合的双向归约。只读中心一格与读取整表的成本不同，逐格多数也不能代替一致解释。该判据未证明充分大层的中心总是缺失。这里按出错表数计损失，一张表内的错误格数不另计。

Use the main desk folding and degree bounds to count primitive roots annihilating the weight difference. For known good tables obtain a linear left inverse. For unknown errors compare the common good tables of two explanations. Whole tables may be changed arbitrarily. Prove the count, linear recovery, unrestricted error readout and cycle equivalence. A majority vote on cells need not provide a consistent explanation. The criterion does not itself exclude late centers.

## 纸面论证

Write $P_s$ for the family of pairs and $U=\{0,\dots,2D-1\}$. The report of a pair $z=(p,q)$ is an array indexed by $0\le a<pq$, whose entries are $\sum_{i\in U,\ i\equiv a\bmod pq} f_i$. A table counts as wrong if at least one of these entries differs. Ignore entries outside the specified ranges.

For the prime counts one may use the elementary lower bound $\pi(x)\gg x/\ln x$. To see it, put $m=\lfloor x/2\rfloor$. The central binomial coefficient is at least $4^m/(2m+1)$. The exponent of each prime in it is a sum of terms $\lfloor2m/p^j\rfloor-2\lfloor m/p^j\rfloor\in\{0,1\}$, so its prime-power contribution is at most $2m$. Comparing logs gives the bound.

With $X=(s+1)^3 2^v$, we have $\log X=O(s+1)$, leaving $\gg(s+1)^2 2^v$ primes after subtracting at most $2^v$ small ones. The number of distinct pairs is therefore $\gg(s+1)^4 2^{2v}$, eventually larger than $(s+1)^2R$.

**已知完好子集。** 固定 $J\subseteq P_s,\ |J|>R$。若两份有理权在这些表上一致，将差写成多项式 $A(X)=\sum_{i<2D}(f_i-g_i)X^i$。每份表迫使 $A$ 在全部 $pq$ 次单位根处消失。只计本原根，不同无序对给出的根集互不重合，每组贡献 $(p-1)(q-1)\ge 2^{2v}$ 个。总根数超过 $R2^{2v}=2\cdot2^{4v}\ge2D$，所以多项式为零。这里可以复用主站的[余类折叠](https://www.goldbach.tech/api/v1/tasks/L-goldbach-hpz40v-fold)和[次数界](https://www.goldbach.tech/api/v1/tasks/L-goldbach-hpz40v-degree)。因观测是有限维有理线性单射，在其像上逐坐标取逆并将线性泛函从像延拓到全部报告空间，即得只依赖层、子集和坐标的有理系数。

**损坏位置未知。** 对接收表寻找任何一份使 $2e+R<N$ 的候选权。若两份候选权的错表数为 $e_1,e_2$，它们在至少 $N-e_1-e_2>R$ 份表上一致，因此在 $U$ 上完全相同。取这个唯一的限制，无候选时取零。将区间外延拓为零即可给出单一读出函数。这里不要求线性算法、处理近似值或事先知道损坏位置。

**应用。** 取 $f_i$ 为题设的零一指示，允许回访。对大层，未损坏的完整报告也满足误表条件。所有准许报告的中心读数都是同一指示值，小于 $1/2$ 等价于中心未入选。该位置属于 $U$。

Set $C=(3h+1)/2=T(h)$. If $C$ qualifies then $h$ is periodic. Conversely the minimum $h>1$ of any positive cycle is odd, and $h\equiv1\bmod 4$ would give $T^2 h=(3h+1)/4<h$. Thus $h\equiv3\bmod4$, $C$ is odd and $h<C<2h$. Starting at $C$ and following sufficiently many laps yields an admissible time at least $s$ for a finite cutoff $t$. The layers $[2^s,2^{s+1})$ cover every positive integer. A bound on the minima leaves only finitely many cycles because the map is deterministic. This is equivalent to boundedness of all positive periodic points.

本题取材于算术观测代数对循环字与真弧的研究。这里还要求处理不知道哪些整表损坏的情形。

## Lean 目标

`Conjectures.Collatz.ArcResilientHistograms`

```lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2;
    let hOK : ℕ → ℕ → Prop := fun D h => D ≤ h ∧ h < 2 * D ∧ 3 ≤ h ∧ h % 4 = 3;
    let C : ℕ → ℕ := fun h => (3*h+1)/2;
    let X : ℕ → ℕ → ℕ → Finset ℕ := fun k h t =>
      (Finset.Ioo h (2*h)).filter (fun x => Odd x ∧ ∃ m : ℕ, 0 < m ∧ k ≤ m ∧ m ≤ t ∧
        T^[m] x = h ∧ ∀ i : ℕ, i ≤ m → h ≤ T^[i] x);
    
    let D : ℕ → ℕ := fun s => 2^s;
    let L : ℕ → Finset ℕ := fun s => (Finset.Ioc (2^((s+3)/4)) ((s+1)^3*2^((s+3)/4))).filter Nat.Prime;
    let P : ℕ → Finset (ℕ × ℕ) := fun s => (L s ×ˢ L s).filter (fun z => z.1 < z.2);
    let U : ℕ → Finset ℕ := fun s => Finset.range (2 * D s);
    let R : ℕ → ℕ := fun s => 2 * 2^(2*((s+3)/4));
    let q : ℕ × ℕ → ℕ := fun z => z.1*z.2;
    let W : ℕ → (ℕ → ℚ) → ℕ × ℕ → ℕ → ℚ := fun s f z a =>
      ∑ i ∈ U s, if i % q z = a then f i else 0;
    let Y : ℕ → ℕ → ℕ → ℕ → ℚ := fun s h t i => if h+i ∈ X s h t then 1 else 0;
    let close : ℕ → (ℕ → ℚ) → (ℕ × ℕ → ℕ → ℚ) → Prop := fun s f Z =>
      2 * ((P s).filter (fun z => ∃ a : ℕ, a < q z ∧ Z z a ≠ W s f z a)).card + R s < (P s).card;
    (∃ S : ℕ, ∀ s : ℕ, S ≤ s → (s+1)^2 * R s < (P s).card) ∧
    (∀ (s : ℕ) (J : Finset (ℕ × ℕ)), J ⊆ P s → R s < J.card →
      ∀ b ∈ U s, ∃ c : ℕ × ℕ → ℕ → ℚ, ∀ f : ℕ → ℚ,
        f b = ∑ z ∈ J, ∑ a ∈ Finset.range (q z), c z a * W s f z a) ∧
    (∃ readout : ℕ → (ℕ × ℕ → ℕ → ℚ) → ℕ → ℚ,
      (∀ (s : ℕ) (f : ℕ → ℚ) (Z : ℕ × ℕ → ℕ → ℚ), close s f Z →
        ∀ b ∈ U s, readout s Z b = f b) ∧
      ((∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → T^[p] x = x → x ≤ M) ↔ (∃ S : ℕ, ∀ (s h t : ℕ) (Z : ℕ × ℕ → ℕ → ℚ),
        S ≤ s → hOK (D s) h → close s (Y s h t) Z → readout s Z (C h - h) < 1/2))))
```
