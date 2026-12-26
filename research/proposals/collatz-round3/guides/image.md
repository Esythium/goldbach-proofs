# 相邻轨道的相遇日期与连续起点的奇步数

[全辑索引](../README.md) · [真实相遇、首达日期与连续起点窗口](image_plus.md)

本页列出数学题面和研究提示。折叠的 Lean 部分是需要证明的命题类型。条件定理只证明显式前提下的结论。

- [相邻起点在第 3 步以后的相遇总数能否检出所有周期](#image-lag-variation)　等价定理
- [用同一规模的相邻相遇表判定正周期点有界](#image-lag-census)　等价定理
- [奇步数极差增量与分层长游程计数](#image-long-runs)　计数恒等式与单调性
- [延长连续起点窗口时平均奇步数极差的统一增量](#image-range-increment)　开放问题 · 真值未定

同日相遇和错日相遇会读出不同的周期信息。另一组问题跟踪同一窗口内的奇步数极差。极差为零仍须另查末点。

快捷映射 $T(2u)=u$、$T(2u+1)=3u+2$。普通映射 C 的奇步只作三倍加一。$J_h(x)$ 数前 h 个快捷输入中的奇数，$P_h(x)=(T^hx,J_h(x))$。相遇只要求终点相同，强相遇另要求奇步数相同。正周期点是有正返回日期的正整数，F₃ 表示这些点有统一上界。它允许多个不同的周期，也不涉及全部轨道是否最终周期。

各题给出普通数学证明或开放问题的边界。有限检查只覆盖列出的整数。记 $W(h,D)$ 为起点 $0≤x<2^h$ 上长度 D 窗口的奇步数极差之和，$G(h,D)=W(h,D+1)-W(h,D)$。

### 极差和的时间递推（image-extreme-ledger）

快捷映射 T 在偶数处减半，在奇数 x 处取 (3x+1)/2。记 Jₕ(x) 为从 x 出发的前 h 个输入中的奇数个数。W(h,D) 是对 0≤x<2ʰ 的所有整数 x，把 Jₕ 在 x 至 x+D−1 上的最大值减最小值后求和。窗口不在 2ʰ 处截断。定义 A(j,D) 时遍历 0≤x<2ʲ，在长度 D 的窗口中分别取 Jⱼ 达到最大及最小的两组位置。每组的第 j 步终点若有奇有偶就贡献 1，否则贡献 0，两组重合也分别计入。证明对 h≥0、D≥1，W(h,D+1)−W(h,D) 等于 j 从 0 到 h−1 的 2^(h−1−j)·(A(j,D+1)−A(j,D)) 之和。

对每个 x 与 $x+2^j$ 比较。由增量公式 $T^j(y+2^j)=T^jy+3^{J_j(y)}$，两个长度 D 窗口在第 j 步有相同的奇步数表，终点奇偶逐个相反。记当前极大、极小为 U,L。在两份窗口中再走一步，极大值只需看原最大组，其他位置至多追平 U。若组内奇偶混合，两份都升一，否则恰有一份升一。因此两份极大值之和为 $2U+1+$ 最大组分裂标记。极小值只需看原最小组，因为其余最多与新最小值相等。两份极小值之和为 $2L+1-$ 最小组分裂标记。相减并求和，即 $W(j+1,D)=2W(j,D)+A(j,D)$。从 $W(0,D)=0$ 迭代，再将 D+1 与 D 两式相减即得。

各日的 $A(j,D+1)-A(j,D)$ 都按有符号量相减。例如 $A(2,3)=2$ 而 $A(2,4)=0$，该项为 $-2$。相关推导见 [Weaver 的文稿，命题 4 的证明](https://rstation.ai/problems/collatz/papers/124/v1)。

**普通步的两个日期（image-two-dates）。** 若 $T^hx=T^ky=z$，在普通时钟下分别走 $h+J_h(x)$、$k+J_k(y)$ 步就到 $z$，因为每个奇输入多走一步。再各走非负步数 $r,s$，末值相同恰当 $C^{\min(r,s)}z$ 再走 $|r-s|$ 步回到自身。这里也允许零步。

## image-lag-variation

**相邻起点在第 3 步以后的相遇总数能否检出所有周期**　等价定理　[L-collatz-image-lag-variation](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-image-lag-variation)

快捷映射 T 在偶数处减半，在奇数 x 处取 (3x+1)/2。对自然数 N,d，记 A(N,d) 为 1 至 N 中满足 T^(3+d)(x)=T³(x+1) 的 x 数目。证明所有有正返回时间的正整数有共同上界，当且仅当存在正整数 D，对任意自然数 N,H，d 从 0 至 H−1 的 |A(N,d+D)−A(N,d)| 之和不超过 (D+2)N。允许空和，起点无需到达 1。

<details><summary>English statement and starting points</summary>

Let T halve even integers and send odd x to (3x+1)/2. For natural N,d let A(N,d) count 1≤x≤N with T^(3+d)(x)=T³(x+1). Prove that positive integers with a positive return time are bounded if and only if there is a positive integer D such that for every natural N,H, the sum of |A(N,d+D)−A(N,d)| over 0≤d&lt;H is at most (D+2)N. Empty sums are allowed. Neither start is required to reach 1.

A return to the right endpoint determines whether a second meeting is possible. Group the dates of a fixed pair modulo D, then compare consecutive source cutoffs to recover one row. In the reverse direction, trace the first three steps of 4c and 4c+1 for odd c on a cycle. Both implications would reduce F₃ to a count with one fixed observation date. Failure for one D only rules out that shift. A negative answer to boundedness needs every D to fail.

</details>

**如何着手**　每次相遇后，右端是否周期决定了左端还能否再次抵达。先给一对固定起点按模 D 的日期分组，再检查两张相邻截断表能否隔离某一行。反向可从任一圈的奇数 c 出发，直接写出 4c 与 4c+1 的前三步。双向证明将 F₃ 转成只有一个固定观测日期的计数问题。若某个 D 失败，只排除该步长，仍须独立处理所有 D 才能否定有界性。

**纸面推导**

**周期的两个等价条件。** 正周期点有界等价于有正整数 D 固定每个正周期点，即在这些点上 T^D 为恒等。正向取有限多个最小周期的乘积。反向固定长度 D 的真实奇偶字，依次代入给出 $2^D T^D x=3^k x+c$，k 为字的奇步数，c 只依赖这个字。因 D>0，偶数 $2^D$ 不等于奇数 $3^k$，每字至多有一个不动点，字数有限。一个周期点的所有返回时刻恰为最小正周期的倍数，可由带余除法得到。圈上从任一点起的最小周期相同，因为各点沿轨道互达。

**逐行变化上界。** 在这样的 D 下，任取正整数 u,v，令 $a_d$ 标记 $T^du=v$。若 v 不在圈上，至多一个 d 成立，否则两次命中给出 v 的正返回。故 $a_d$ 与 $a_{d+D}$ 至多在两个非负 d 上不同。若 v 在圈上，则 $a_d=1$ 蕴含 $a_{d+D}=1$，每条模 D 等差列至多改变一次。两种情形合计用统一上界 D+2。这里不要求 u 入圈。

**正向。** 逐行取 $u=T^3x,v=T^3(x+1)$。先把总人数的差取绝对值，再用三角不等式，得到 N(D+2) 的上界。

**反向。** 对固定 x≥1，比较 N=x 与 N=x−1 两个截断。两表人数相减恰是第 x 行的标记，故此行的步长 D 变化总数在任意 H 内都不超过 $(D+2)(2x-1)$。每个正圈都有奇数 c，否则持续减半不可能返回。从 $4c$ 依次走到 $2c,c,(3c+1)/2$，从 $4c+1$ 依次走到 $6c+2,3c+1,(3c+1)/2$。取 x=4c，该行恰标记圈长 p 的非负倍数。若 p 不整除 D，每个 p 的倍数都是一次变化，任意大的 H 与上界矛盾。因此每个 p 都整除 D，用开头的等价条件即得结论。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let Q : ℕ → ℕ → Prop := fun x d => V (3 + d) x = V 3 (x + 1); let A : ℕ → ℕ → ℕ := fun N d => ((Finset.Icc 1 N).filter (fun x => Q x d)).card; ((∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → V p x = x → x ≤ M) ↔ (∃ D : ℕ, 0 < D ∧ ∀ N H : ℕ, (∑ d ∈ Finset.range H, Nat.dist (A N (d + D)) (A N d)) ≤ (D + 2) * N)))
~~~

</details>

## image-lag-census

**用同一规模的相邻相遇表判定正周期点有界**　等价定理　[L-collatz-image-lag-census](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-image-lag-census)

快捷映射 T 在偶数处减半，在奇数 x 处取 (3x+1)/2。对自然数 N 和正整数 D，逐格检查 1≤x≤N、0≤d&lt;N。比较 T^(N+d)(x)=T^N(x+1) 和 T^(N+d+D)(x)=T^N(x+1) 两个等式。记 E(N,D) 为恰有一个等式成立的格数。证明所有有正返回时间的正整数存在共同上界，当且仅当存在一个固定 D&gt;0 使 E(N,D)⁶≤N⁷ 在任意大的自然数 N 上成立。不要求轨道到达 1。

<details><summary>English statement and starting points</summary>

Let T halve even integers and send odd x to (3x+1)/2. For a natural number N and a positive integer D, inspect 1≤x≤N and 0≤d&lt;N. Let E(N,D) count cells where exactly one of the equalities T^(N+d)(x)=T^N(x+1) and T^(N+d+D)(x)=T^N(x+1) holds. Prove that positive integers having a positive return time are bounded if and only if a single D&gt;0 satisfies E(N,D)⁶≤N⁷ for arbitrarily large natural N. No assumption about reaching 1 is imposed.

Each row compares two visits to a fixed target. Start by distinguishing targets with and without a positive return. For a cycle whose period does not divide D, pick an odd point and use residues modulo 9 to construct many distinct odd starts reaching it within a deadline. Turn each start into an adjacent pair and count its cells at every large scale. Both implications would connect F₃ to a single-scale estimate on actual orbits. A few exceptional scales do not refute the right side, and the reduction supplies no independent upper estimate.

</details>

**如何着手**　每行比较的是一个固定终点能否在两个日期命中。可先分析终点有无正返回，再从周期不整除 D 的圈上选一个奇点，按模 9 的实际余类构造限时抵达它的不同奇数。把每个来路转成一对相邻起点，核查能否在每个大规模都提供足够多的格子。若双向归约成立，便把 F₃ 接到单一规模的真轨道估计。仅在少数规模制造异常不会推翻右侧，也没有给它的独立上界。

**纸面推导**

**周期的两个等价条件。** 正周期点有界等价于有正整数 D 固定每个正周期点，即在这些点上 T^D 为恒等。正向取有限多个最小周期的乘积。反向固定长度 D 的真实奇偶字，依次代入给出 $2^D T^D x=3^k x+c$，k 为字的奇步数，c 只依赖这个字。因 D>0，偶数 $2^D$ 不等于奇数 $3^k$，每字至多有一个不动点，字数有限。一个周期点的所有返回时刻恰为最小正周期的倍数，可由带余除法得到。圈上从任一点起的最小周期相同，因为各点沿轨道互达。

**逐行变化上界。** 在这样的 D 下，任取正整数 u,v，令 $a_d$ 标记 $T^du=v$。若 v 不在圈上，至多一个 d 成立，否则两次命中给出 v 的正返回。故 $a_d$ 与 $a_{d+D}$ 至多在两个非负 d 上不同。若 v 在圈上，则 $a_d=1$ 蕴含 $a_{d+D}=1$，每条模 D 等差列至多改变一次。两种情形合计用统一上界 D+2。这里不要求 u 入圈。

**正向。** 在第 N 步取 $u=T^N x,v=T^N(x+1)$。逐行结论给 $E(N,D)≤(D+2)N$，故 $N≥(D+2)^6$ 时即有 $E(N,D)^6≤N^7$。

**反向。** 若正周期点无界，固定任意 D>0。由开头的等价条件，有最小周期 p 不整除 D 的圈，取其中一个奇点 c。它与 3 互素，因为从任意奇点走一步所得模 3 非零，后续减半也保持此性质，绕回即得。

对每个与 3 互素的正奇数 z，从 1 至 6 选两个 e，使 $2^e z$ 模 9 分别为 4、7。它们存在且互异，因为 2 的前六次幂模 9 遍历单位群。于是 $w=(2^e z-1)/3$ 是正奇数、与 3 互素且 $w<32z$。确切有 $3w+1=2^e z$，所以 T 从 w 到下个奇数恰走 e 步且落到 z。不同 z 的孩子不会相同，因为下个奇数唯一，同一 z 的两个孩子也不同。从 c 反接 r 层得 $2^r$ 个不同奇数 u，均不超过 $32^r c$，均在至多 6r 步内到 c。这里只在同一层去重，允许不同层交叠。

对每个 $N≥4c$ 取最大 r 使 $4c·32^r≤N$。则 $N<128c·32^r$，故 $(2^r)^5>N/(128c)$。又 $3+6r≤4·32^r≤N$，首个不等式由归纳可得。对每个 u 用 $x=4u$。从 x 与 x+1 分别经 $2u,u$ 和 $6u+2,3u+1$，三步后同在 Tu。第 N 步二者已在该圈同一点，即使 u=c 也成立。每个 $0≤d<N$ 中 p 的倍数都使第一个等式真而第二个假，故 $pE(N,D)≥2^r N$。若 $E^6≤N^7$，取三十次幂比较得到 $N^{36}<(128c)^6p^{30}N^{35}$，从而 $N<(128c)^6p^{30}$。这不能发生在任意大的 N 上。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let Q : ℕ → ℕ → ℕ → Prop := fun N x d => V (N + d) x = V N (x + 1); let E : ℕ → ℕ → ℕ := fun N D => ∑ x ∈ Finset.Icc 1 N, ((Finset.range N).filter (fun d => ¬ (Q N x d ↔ Q N x (d + D)))).card; ((∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → V p x = x → x ≤ M) ↔ (∃ D : ℕ, 0 < D ∧ ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ E N D ^ 6 ≤ N ^ 7)))
~~~

</details>

## image-long-runs

**奇步数极差增量与分层长游程计数**　计数恒等式与单调性　[L-collatz-image-long-runs](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-image-long-runs)

快捷映射 T 在偶数处减半，在奇数 x 处取 (3x+1)/2。记 Jₕ(x) 为从 x 出发的前 h 个输入中的奇数个数。W(h,D) 是对 0≤x&lt;2ʰ 的所有整数 x，把 Jₕ 在 x 至 x+D−1 上的最大值减最小值后求和。窗口不在 2ʰ 处截断。对每个 1≤k≤h，以 Jₕ&lt;k 的真假标记整数。G(h,D) 合计各 k 下 0≤x&lt;2ʰ 中标记与其后 D 个整数各自相反的 x 数目。证明对所有 h≥0、D≥1，W(h,D+1)=W(h,D)+G(h,D)，且 G(h,D+1)≤G(h,D)。

<details><summary>English statement and starting points</summary>

Let T halve even integers and send odd x to (3x+1)/2. Write Jₕ(x) for the number of odd inputs in the first h steps from x. Let W(h,D) sum, over integers 0≤x&lt;2ʰ, the range (maximum minus minimum) of Jₕ on x through x+D−1. Do not clip windows at 2ʰ. For each threshold 1≤k≤h, mark integers according to whether Jₕ&lt;k. Sum over k the number of 0≤x&lt;2ʰ whose mark differs from that of each of the next D integers. Call the total G(h,D). For h≥0 and D≥1 prove W(h,D+1)=W(h,D)+G(h,D) and G(h,D+1)≤G(h,D).

An integer range counts the thresholds it crosses. Verify the period of Jₕ, compare a window with the one obtained by deleting its left endpoint, and identify which thresholds disappear. The identity makes long runs available for testing a bound on range increments. Check thresholds with constant marks and windows crossing the representative boundary. An exact count still needs an independent estimate summed over thresholds.

</details>

**如何着手**　每个整数极差都可按它跨过的整数阈值逐层计费。先核对 Jₕ 的平移周期，把长度 D+1 的窗口与去掉左端后的窗口比较，再判定单个阈值何时只被较长窗口跨过。所得等式让长游程计数可用于检验极差增量猜想。反查时应留意某一阈值上整段同号的窗口，以及右端越过标准代表范围的窗口。即使证明等式，控制各层的总数仍需新估计。

**纸面推导**

把 x 增加 $2^h$ 后，第 j 步终点增加 $2^{h-j}3^{J_j(x)}$，由逐步代入归纳得到，因为 j<h 时两输入同奇偶。因此 $J_h$ 以 $2^h$ 为周期。固定 x,D>0 时的极差（x 也允许为 0）恰为使整个窗口同时有小于 k 和不小于 k 的值的 k 的数量，范围在 1 至 h。删掉最左端 x，某个这样的阈值丢失当且仅当后 D 个标记全都和 x 相反。逐阈值相加，再对一个整周期的 x 求和。长度 D 的右窗从 x+1 开始，按周期性其总贡献仍为 W(h,D)。这就给出等式。把 D 加一使相反标记条件多检查一个位置，见证集合只会缩小。h=0 时阈值集合为空，等式两边均为零。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let J : ℕ → ℕ → ℕ := fun h x => ((Finset.range h).filter (fun i => V i x % 2 = 1)).card; let U : ℕ → ℕ → ℕ → ℕ := fun h x D => (Finset.range D).sup (fun i => J h (x + i)); let L : ℕ → ℕ → ℕ → ℕ := fun h x D => h - (Finset.range D).sup (fun i => h - J h (x + i)); let W : ℕ → ℕ → ℕ := fun h D => ∑ x ∈ Finset.range (2 ^ h), (U h x D - L h x D); let B : ℕ → ℕ → ℕ → ℕ → Prop := fun h D k x => ∀ i : ℕ, i < D → ¬ (J h x < k ↔ J h (x + 1 + i) < k); let G : ℕ → ℕ → ℕ := fun h D => ∑ k ∈ Finset.Icc 1 h, ((Finset.range (2 ^ h)).filter (B h D k)).card; ∀ h D : ℕ, 0 < D → W h (D + 1) = W h D + G h D ∧ G h (D + 1) ≤ G h D)
~~~

</details>

## image-range-increment

**延长连续起点窗口时平均奇步数极差的统一增量**　开放问题 · 真值未定　[L-collatz-image-range-increment](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-image-range-increment)

快捷映射 T 在偶数处减半，在奇数 x 处取 (3x+1)/2。记 Jₕ(x) 为从 x 出发的前 h 个输入中的奇数个数。W(h,D) 是对 0≤x&lt;2ʰ 的所有整数 x，把 Jₕ 在 x 至 x+D−1 上的最大值减最小值后求和。窗口不在 2ʰ 处截断。以下是开放问题，真值未知。是否有正整数 C 对所有 h≥0、D≥1 满足 D·(W(h,D+1)−W(h,D))≤C·2ʰ？反例须使左边除以 2ʰ 无界。固定 h 或固定 D 的检查不足以确定联合上界。

<details><summary>English statement and starting points</summary>

Let T halve even integers and send odd x to (3x+1)/2. Write Jₕ(x) for the number of odd inputs in the first h steps from x. Let W(h,D) sum, over integers 0≤x&lt;2ʰ, the range (maximum minus minimum) of Jₕ on x through x+D−1. Do not clip windows at 2ʰ. This is an open problem of unknown truth. Is there a positive integer C such that D·(W(h,D+1)−W(h,D))≤C·2ʰ for all h≥0 and D≥1? A refutation requires an unbounded normalized left side after division by 2ʰ. Fixed-h or fixed-D checks do not settle uniformity.

Open, with truth unknown. Cut Jₕ at each integer threshold. The increment counts monochromatic runs of length at least D. Compare consecutive doubling scales and try to couple the counts across thresholds. Charging each level separately loses a factor h, and a fixed-length estimate is insufficient. Full-period enumeration through h=17 gave a maximum normalized value of 4335/2048. A proof would give logarithmic mean range. A disproof needs an unbounded ratio and would still allow a logarithmic bound on the total.

</details>

**如何着手**　开放问题，真值未知。把 Jₕ 在每个整数阈值处分成两色，增量恰数所有长度至少 D 的同色游程。可先比较相邻二倍尺度，再找各阈值互相制约的计数界。逐阈值分开估计会损失 h，已有固定长度结论也不足。h≤17 的整周期枚举中归一化最大值为 4335/2048。正解将给出对数阶的平均极差上界。反证需构造无界比值，只说明统一增量估计失效，仍可有对数阶总量。

**已知切入点与缺口**

真值未知。记 $G(h,D)=W(h,D+1)-W(h,D)$。长游程与上面的时间递推给出两种精确读法。每个非恒定阈值在整周期内的长游程彼此不交，单独至多 $2^h/D$ 个，但朴素累加多出 h。另一种读法中，相邻长度的极值组分裂分数相减可有负号，逐日丢弃负项并没有给出所需上界。

一个等价的检验是 $W(h,2D)-W(h,D)≤C'2^h$ 对所有 h,D≥1 一致成立。正向把 D 个增量相加并用 $G(h,D)$ 的上界。反向取 $m=⌈D/2⌉$，从 m 至 2m−1 的增量均不小于 $G(h,D)$，故 $DG(h,D)≤2C'2^h$。h=0 自动通过。若正解，则 $W(h,D)/2^h≤C(1+\ln D)$。当 $D=2^h$ 时每个窗口都含全偶和全奇的 h 步字（取模 $2^h$ 为 0 和 −1 的数），平均极差恰为 h，所以对数阶不可普遍降低。

有限检查从 $J_0(0)=0$ 和终点 0 出发。将 j 步表复制为两份，第二份终点逐个加 $3^{J_j}$，再对两份按终点奇偶更新。每层逐阈值列出与前一位标记不同的循环下标，取相邻下标差，含跨末首的一项。将所有这些差按长度汇总，倒序累积即 G；恒定阈值不贡献。0≤h≤17 的最大 $DG/2^h$ 为 4335/2048，取在 h=17、D=5、G=55488。D≥2ʰ 时增量恒为零。有限检查没有控制 h 趋于无穷时的阈值总数。

即使已经得到平均极差为窗口长度的对数阶上界，利用增量单调性直接相除仍多出一个对数。这里要求去掉这个因子。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let J : ℕ → ℕ → ℕ := fun h x => ((Finset.range h).filter (fun i => V i x % 2 = 1)).card; let U : ℕ → ℕ → ℕ → ℕ := fun h x D => (Finset.range D).sup (fun i => J h (x + i)); let L : ℕ → ℕ → ℕ → ℕ := fun h x D => h - (Finset.range D).sup (fun i => h - J h (x + i)); let W : ℕ → ℕ → ℕ := fun h D => ∑ x ∈ Finset.range (2 ^ h), (U h x D - L h x D); ∃ C : ℕ, 0 < C ∧ ∀ h D : ℕ, 0 < D → D * W h (D + 1) ≤ D * W h D + C * 2 ^ h)
~~~

</details>
