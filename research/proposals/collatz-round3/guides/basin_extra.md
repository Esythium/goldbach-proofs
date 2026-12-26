# 同日相遇的有限覆盖与移动目标

[全辑索引](../README.md) · [两名访客能否在同一天相遇](basin.md) · [从相邻起点到全体有序对](basin_plus.md)

本页列出数学题面和研究提示。折叠的 Lean 部分是需要证明的命题类型。条件定理只证明显式前提下的结论。

- [移动目标在同一日用有限个末值覆盖访客的统一误差](#basin-moving-capacity)　条件定理

把固定目标的访客配对问题扩到目标也随观察范围移动的情形。绝对误差以全部起点数为尺度。下界只需同步类的计数，上界还要用题设的两项一致估计。固定目标的相对结论（basin-fixed-capacity）另需访客数有正下密度，或直接按日期枚举稀疏的访客。

## basin-moving-capacity

**移动目标在同一日用有限个末值覆盖访客的统一误差**　条件定理　[L-collatz-basin-moving-capacity](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-basin-moving-capacity)

快捷 T 偶数减半、奇数 n 取 (3n+1)/2。p(x) 为正起点 x 的最小正重复时差，无重复取 0。在 [1,X] 中，F 数访问正目标 t 的起点，Nᵣₛ 数其中首达步数和此前奇输入数模 m 为 r,s 者，U(x)、W(x) 分别数与 x 同日相遇和允许异日相遇者，均含零步。任意正整数 b 下，选同一日期及至多 b 个末值，能覆盖的访客最大数至少为 L=min(1,b/p(t))F。除以零的项按零计。再假设每个固定正整数 m 下，X/t 趋无穷时 m²Nᵣₛ=F+o(X) 对 t,r,s 一致，且 X 趋无穷时 U(x)=W(x)/p(x)+o(X) 对 x 一致。证明固定 b 后每给 ε&gt;0，存在自然数 K，使所有正目标 t 和全部整数 X≥Kt 的最大覆盖数至多为 L+εX。

<details><summary>English statement and starting points</summary>

The shortcut T halves evens and sends odd n to (3n+1)/2. Write p(x) for the least positive repeat gap from positive x, or zero for no repeat. In [1,X], F counts visitors to positive t, and Nᵣₛ counts those visitors whose first hitting time and preceding odd input count are r,s modulo m. Let U(x) and W(x) count starts meeting x at equal times and at possibly different times, respectively. Allow zero steps. For every positive integer b show that the maximum number of visitors covered at a common date by at most b endpoint values is at least L=min(1,b/p(t))F, interpreting division by zero as zero. Further assume that for each fixed positive integer m, m²Nᵣₛ=F+o(X) uniformly in t,r,s as X/t grows without bound, and that U(x)=W(x)/p(x)+o(X) uniformly in positive x as X grows without bound. Prove that for each fixed b and ε&gt;0 there is a natural K such that this maximum is at most L+εX for every positive t and integer X≥Kt.

First visit residues are controlled for each fixed modulus, so a varying period cannot be substituted directly. Group visitors by hitting dates and take the largest groups to realize the exact lower bound at a common date. Split by period size. Small periods need finitely many moduli, while long periods and trajectories without repeats use uniform bounds on whole synchronization classes. Allow the target, date and endpoints to be chosen after observation. The error is measured against all starts. This does not give relative accuracy for sparse visitors or allow the number of endpoints to grow arbitrarily with X.

</details>

**如何着手**　首达余类均分只逐个固定模数成立，不能直接把随目标变化的周期代入。先按首达日期分组，选人数最多的若干组，证明在某一共同日期能达到无误差下界。再把周期按大小切开。短周期只需有限多个模数，长周期和无重复轨道可借全体同步类的一致人数界。交付须允许后选目标、日期和末值。误差按全部起点计，稀疏访客不能据此得到相对精度，末值个数也不能随 X 任意增长。

**纸面推导**

固定 $t,X$，设 $p=p(t)$。对两个访客，其首达日期为 $u\le v$。若二者同日相遇，把该日推迟到 $k\ge v$，就有 $T^{k-v}t=T^{k-v+v-u}t$。反向若存在相差 $v-u$ 步的相等项，则较早下标加 $v$ 就是相遇日。若 $p>0$，正重复时差恰为 $p$ 的正倍数。事实上一次相等从此保持，把它推迟到周期尾，若时间差除以 $p$ 余数为正，就给出更小正重复时差。每个倍数在周期尾均可实现。若 $p=0$，只能有 $u=v$。

因此访客同步类在 $p>0$ 时按首达日期模 $p$ 划分，在 $p=0$ 时按精确日期划分。任意日期的一个末值至多覆盖一个类的一部分。反向对有限前缀中全部能相遇的访客对各取一次相遇日期，连同零取最大值。到该日每个非空类恰占一个末值，不同类不会共用末值。因此最大覆盖数就是最大的 $b$ 个类人数之和，不足补零。若 $p>0$，将人数为零的相位也计入，最大的 $\min(b,p)$ 项平均不小于全部 $p$ 项平均 $F/p$。这给出无误差下界。若 $p=0$ 或访客为空，下界为零。此部分无需任何渐近假设。

现在固定 $b\ge1$ 和 $\varepsilon>0$。取正整数 $P$ 使 $b/P\le\varepsilon/2$，记 $\eta=\varepsilon/(2b)$。对 $1\le p\le P$，按第一项假设分别为 $m=1,\ldots,P$ 取精度 $\eta$ 的门槛，再取有限最大值。在此范围，用 $m=p$，对第二个坐标的 $p$ 种余数求和得每一相位人数至多
$$\frac Fp+\frac{\eta X}p.$$
故最大的 $\min(b,p)$ 项之和至多 $L+b\eta X$。

若 $p>P$ 或 $p=0$，对所取日期和每个实际覆盖了访客的末值，任选这个末值下的一名访客 $x$。其余同末值访客均计在 $U(x)$ 中。又 $x$ 的轨道从访问 $t$ 之后复制 $t$ 的尾部，任何更早出现的重复也能推迟到此后，所以 $p(x)=p$。第二项假设的精度取 $\eta$，起效点与所选 $x$ 无关。因 $W(x)\le X$，每个末值的贡献在 $p>P$ 时至多 $X/P+\eta X$，在 $p=0$ 时至多 $\eta X$。总数至多 $bX/P+b\eta X\le\varepsilon X$，当然也至多 $L+\varepsilon X$。

最后取 $K$ 为上述有限个门槛、第二项假设的起效点与 1 的最大值。因 $t\ge1$，$X\ge Kt$ 同时保证全部所需比较。此处 $P,\eta,K$ 都可依赖 $b$，不声称对任意增长的 $b$ 有同一误差率。

固定 $t$ 有 $F\ge cX$ 时，除以 $F$ 即得原有相对极限。若 $3\mid t$，所有访客恰为 $2^jt$，因为奇步后不能再到达 3 的倍数。此时 $F$ 至多对数增长，绝对误差不能直接给出相对结论。另按连续首达日期 $0,\ldots,F-1$ 分组，可单独恢复固定目标时的相对极限。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let q : ℕ → ℕ → ℕ := fun h x => ∑ i ∈ Finset.range h, (Tn i x % 2); let fstHit : ℕ → ℕ → ℕ → Prop := fun x t k => Tn k x = t ∧ ∀ j : ℕ, j < k → Tn j x ≠ t; let A : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := fun t X m r s => cnt X (fun i => ∃ k : ℕ, fstHit (i + 1) t k ∧ k % m = r % m ∧ q k (i + 1) % m = s % m); let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let F : ℕ → ℕ → ℝ := fun t X => (cnt X (fun i => R (i + 1) t) : ℝ); let S : ℕ → ℕ → Prop := fun x y => ∃ k : ℕ, Tn k x = Tn k y; let J : ℕ → ℕ → Prop := fun x y => ∃ i j : ℕ, Tn i x = Tn j y; let U : ℕ → ℕ → ℝ := fun x X => (cnt X (fun i => S x (i + 1)) : ℝ); let W : ℕ → ℕ → ℝ := fun x X => (cnt X (fun i => J x (i + 1)) : ℝ); let ret : ℕ → ℕ → Prop := fun t p => 0 < p ∧ ∃ a : ℕ, Tn (a + p) t = Tn a t; let per : ℕ → ℕ → Prop := fun t p => (p = 0 ∧ ∀ d : ℕ, ¬ ret t d) ∨ (ret t p ∧ ∀ d : ℕ, d < p → ¬ ret t d); let B : ℕ → ℕ → ℕ → Finset ℕ → ℝ := fun t X k D => (cnt X (fun i => R (i + 1) t ∧ Tn k (i + 1) ∈ D) : ℝ); let L : ℕ → ℕ → ℕ → ℕ → ℝ := fun t X p b => (if p = 0 then 0 else min 1 ((b : ℝ) / p)) * F t X; (∀ t X p b : ℕ, 0 < t → per t p → 0 < b → ∃ (k : ℕ) (D : Finset ℕ), D.card ≤ b ∧ L t X p b ≤ B t X k D) ∧ ((∀ m : ℕ, 0 < m → ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ t X r s : ℕ, 0 < t → K * t ≤ X → |(m : ℝ) ^ 2 * (A t X m r s : ℝ) - F t X| ≤ ε * X) → (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X x p : ℕ, N ≤ X → 0 < x → per x p → |U x X - (if p = 0 then 0 else W x X / (p : ℝ))| ≤ ε * X) → (∀ b : ℕ, 0 < b → ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ (t X p k : ℕ) (D : Finset ℕ), 0 < t → per t p → K * t ≤ X → D.card ≤ b → B t X k D ≤ L t X p b + ε * X)))
~~~

</details>
