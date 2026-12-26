# 约分分母、余数计数与真实整数回返

[全辑索引](../README.md) · [旋转分子的公因数与正整数周期](integer.md)

本页列出数学题面和研究提示。折叠的 Lean 部分是需要证明的命题类型。条件定理只证明显式前提下的结论。

- [非整数层的一致衰减与固定加项的互素周期点](#integer-layer-criterion)　等价定理
- [模五余数游走的精确极值、缺失余数与偏差](#integer-five-deficit)　极值与取等条件
- [两种极值块的逆序数、模二十五截距与分母五筛选](#integer-five-inversions)　同余判据与计数
- [逐约数分配弧长和奇重预算的全表上界](#integer-divisor-budget)　数学推导
- [任意中心的公因数和与短弧加权误差](#integer-sliding-gcd)　数学推导
- [固定缺口的多种补法与约分分母总和](#integer-completion-count)　数学推导
- [单一素因子上界与中间公因数造成的定量损失](#integer-prime-witness)　上界与取等条件

给定一个循环字，先把每个旋转展开成仿射式，再考察分母约掉了多少。固定分母与所有分母一起变化是两种不同的问题。下文先给出一个对全部非整数层同时成立的估计所需的精确条件。独立证明这个估计依然开放。

### 统一记号和基础事实

位置从 0 开始，循环字 $s$ 按模 $n$ 延拓，$K=\sum_{i<n}s_i>0$，$D=2^n-3^K>0$。令
$$
F_i=\sum_{0\le t<n,\ s_{i+t}=1}2^t3^{\sum_{t<j<n}s_{i+j}},\quad
g=\gcd(D,F_0),\quad Q=D/g,\quad b_i=F_i/g .
$$
写 $R=\{F_i:0\le i<n\}$，$p=|R|$，$E=\sum_{u,v\in R}\gcd(D,|u-v|)$。在 $E$ 中只取去重后的有序对，包括对角。若另按标号位置计数，会特别说明。

[Halbeisen 与 Hungerbühler，1997，§2 引理 1、2 和式 (3)–(4)](https://www.math.ch/norbert.hungerbuehler/publications/Optimal_bounds_for_the_length_of_rational_Collatz_cycles.pdf#page=2) 已给出奇分母有理数上的分支相容和整字仿射式。这里复述用到的部分。按所给分支走 $n$ 步，每步作 $x\mapsto(3^{s_i}x+s_i)/2$。逐步复合给出 $(3^Kx+F_i)/2^n$ 和唯一正不动点 $F_i/D$。移一步得到下一旋转的不动点，故
$$
2F_{i+1}=3^{s_i}F_i+s_iD.
$$
因 $D$ 与 6 互素，$\gcd(D,F_i)=g$ 与 $i$ 无关，$b_i$ 都与 $Q$ 互素。约分后
$$
2b_{i+1}=3^{s_i}b_i+s_iQ,\qquad b_i\equiv s_i\pmod2.
$$
重复出现同一 $b_i$ 必向前重复同一段字和同一串数。取首个 $j>0$ 使 $b_j=b_0$，则 $j$ 为周期，所有回返长度均被 $j$ 整除，否则取余得到更早回返。前 $j$ 个数互异，否则把一对重复同时推至较晚者下标等于 $j$ 就得到更早回返。故 $j=p$ 且 $p\mid n$。

任一长度 $h$ 的弧内若有 $w$ 个 1，模 $Q$ 连乘给出 $2^h b_{i+h}\equiv3^w b_i$。消去单位后有
$$
\gcd(Q,|b_{i+h}-b_i|)=\gcd(Q,|2^h-3^w|),\qquad
E=g\sum_{i,j<p}\gcd(Q,|b_i-b_j|).
$$
这些等式也适用于跨尾弧。对以 $q$ 为奇加项的映射 $T_q$，偶数减半，奇数 $x$ 送至 $(3x+q)/2$。上式说明 $b_i$ 依照 $T_Q$ 的真实奇偶分支运动。$Q=1$ 才是原快捷映射，对 $Q>1$ 的估计须另行说明其适用范围。

关于本原圈的背景，参见 [Belaga 与 Mignotte（2006），定义 3 与猜想 2(2)](https://dmtcs.episciences.org/articles/3512/download#page=8)。这里的本原性指与加项互素。下文的分母层判据只涉及固定加项 $q>1$ 的部分，明确排除了 $q=1$。周期有界与这些本原圈有限等价，因为每个给定的字至多确定一个正返回起点。

## integer-layer-criterion

**非整数层的一致衰减与固定加项的互素周期点**　等价定理　[L-collatz-integer-layer-criterion](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-integer-layer-criterion)

取长 n≥1 的循环二进字，位置从 0 起，含 K≥1 个 1，要求 D=2ⁿ−3ᴷ&gt;0。对从 i 起的 n 位，令 Fᵢ 为每个 1 所在相对位置 t 的 2ᵗ·3ʲ 之和，j 数这 n 位中严格晚于 t 的 1。令 Q=D/gcd(D,F₀)，R 为 F₀ 至 Fₙ₋₁ 的去重集，p=|R|。对 R 中有序对 u,v 累加 gcd(D,|u−v|) 得 E，含对角。对 q&gt;1 且与 6 互素，T\_q 偶数减半，奇数 x 送至 (3x+q)/2。证明两命题等价。其一，对每个实数 ε&gt;0 有统一自然数 P，使所有满足 Q&gt;1 且 E≥εDp² 的字均有 p≤P。其二，对每个上述固定 q，T\_q 中与 q 互素的正周期点有共同上界，界可随 q 变化。仅证明等价。

<details><summary>English statement and starting points</summary>

Take a cyclic binary word of length n≥1 with K≥1 ones and D=2ⁿ−3ᴷ&gt;0. In the n digits starting at i, let Fᵢ be the sum of 2ᵗ·3ʲ over positions t occupied by ones, with positions numbered from zero and j the number of later ones in those n digits. Put Q=D/gcd(D,F₀), let R be the set of distinct values among F₀ through Fₙ₋₁ and write p=|R|. Sum gcd(D,|u−v|) over ordered pairs u,v from R to obtain E, including the diagonal. For each integer q&gt;1 coprime to 6, let T\_q halve even inputs and send odd x to (3x+q)/2. Prove that the following assertions are equivalent. For every real ε&gt;0 there is a natural P such that all words with Q&gt;1 and E≥εDp² satisfy p≤P. For each such fixed q, the positive periodic points of T\_q coprime to q are bounded, with a bound allowed to depend on q. Prove only the equivalence.

Start with the affine formula for rational cycles. Divide every rotated numerator by its common gcd with D and check its parity. In reverse, read the least return from a point coprime to q. For the other implication use a large denominator bound to leave only finitely many q for each ε. Examples at a few small q cannot give uniformity. Both directions are needed to connect the mean over words with fixed addends. The exclusion of q=1 leaves boundedness for the original map undecided.

</details>

**如何着手**　从有理圈的仿射展开开始，把各旋转分子除以与 D 的共同最大公因数，并检查一步的奇偶性。对固定 q，逆向必须从互素点读最短返回。另一方向还要用大分母估计，证明给定 ε 后只有有限多个 q 需要处理。只逐个构造某些小分母上的例子不足以得出一致性。两个方向交齐后才把全字平均问题转给固定加项。排除 q=1 后本题不直接判定原映射正周期点是否有界。

**纸面推导**

**由字到固定加项，再由真圈回到字。** 按前言，$Q>1$ 时，$b_0$ 是 $T_Q$ 的正周期点，且与 $Q$ 互素，最小周期为 $p$。反向固定 $q>1$ 且 $\gcd(q,6)=1$，取与 $q$ 互素的正周期点 $x$，按最短返回 $n$ 读对应的奇偶字。至少有一个奇步，否则连续减半不能回到正数。全圈展开给
$$
(2^n-3^K)x=qF_0>0 .
$$
所以 $D>0$，$F_0/D=x/q$ 已在右侧约为最简，故 $Q=q$ 且 $b_0=x$，进而 $p=n$。不假定某个给定 $q$ 一定有这样的圈。若放掉互素性，$T_5$ 的 $5,10$ 就来自分母 1 的圈。

**一个对全部大分母适用的界。** 取整数 $h\ge1$，假定 $Q\ge h^2 3^h$。固定 $i<p$，令 $J$ 收集那些满足
$$
\ell_j=Q/\gcd(Q,|b_i-b_j|)<h
$$
的 $j<p$。任取其中两个标号 $u,v$，由 $Q\mid\ell_j(b_i-b_j)$ 得 $Q\mid\ell_u\ell_v(b_u-b_v)$。因此 $\gcd(Q,|b_u-b_v|)\ge Q/(\ell_u\ell_v)\ge3^h$。在 $J$ 内沿圈依次连接相邻标号，若只有一个标号则走满 $p$ 步。任意一段长度 $l>0$、奇重 $w$ 满足
$$
3^h\le\gcd(Q,|2^l-3^w|)\le|2^l-3^w|<3^l.
$$
两幂奇偶不同，故差非零。于是 $h|J|\le p$，空集亦可。此行 $J$ 内各项至多 $D$，其余至多 $D/h$，累加所有行得 $hE\le2Dp^2$。

**等价性。** 设每个固定 $q$ 的互素周期点均有上界 $B_q$。给定 $\varepsilon>0$，取 $h>2/\varepsilon$。若 $E\ge\varepsilon Dp^2$，上式迫使 $Q<h^23^h$，故只余有限多个 $Q>1$。每层的 $p$ 个互异正整数都不超过 $B_Q$，从而 $p\le B_Q$。取这些界和 0 的最大值即得统一 $P$。

反向固定 $q$，取 $\varepsilon=1/q$。前述真实互素圈所给字的每个公因数都至少为 $g=D/q$，故 $E\ge Dp^2/q$，得到 $n=p\le P$。有限长度内只有有限多个奇偶字，每个字至多给出一个 $x=qF_0/D$，于是这些 $x$ 有界。两向均未要求不同 $q$ 共享点值上界。

关于全部正整数圈的固定加项有限性猜想，见 [Belaga 的论文，§1](https://www.impan.pl/shop/en/publication/transaction/download/product/82606#page=1)。这里只取与加项互素的周期点，并排除 $q=1$。这一限制很重要。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ → ℕ := fun q x => if x % 2 = 0 then x / 2 else (3 * x + q) / 2; let U : ℕ → Finset ℕ → ℕ → Finset ℕ := fun n s i => (Finset.range n).filter (fun j => (i + j) % n ∈ s); let F : ℕ → Finset ℕ → ℕ → ℕ := fun n s i => (U n s i).sum (fun t => 2 ^ t * 3 ^ ((U n s i).filter (fun j => t < j)).card); let D : ℕ → Finset ℕ → ℕ := fun n s => 2 ^ n - 3 ^ s.card; let R : ℕ → Finset ℕ → Finset ℕ := fun n s => (Finset.range n).image (F n s); let E : ℕ → Finset ℕ → ℕ := fun d r => r.sum (fun u => r.sum (fun v => Nat.gcd d ((u - v) + (v - u)))); ((∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ (n : ℕ) (s : Finset ℕ), 0 < n → s ⊆ Finset.range n → 0 < s.card → 3 ^ s.card < 2 ^ n → let d := D n s; let p := (R n s).card; let q := d / Nat.gcd d (F n s 0); 1 < q → ε * (d : ℝ) * (p : ℝ) ^ 2 ≤ (E d (R n s) : ℝ) → p ≤ P) ↔ (∀ q : ℕ, 1 < q → Nat.Coprime q 6 → ∃ B : ℕ, ∀ x a : ℕ, 0 < x → Nat.Coprime x q → 0 < a → (T q)^[a] x = x → x ≤ B)))
~~~

</details>

## integer-five-deficit

**模五余数游走的精确极值、缺失余数与偏差**　极值与取等条件　[L-collatz-integer-five-deficit](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-integer-five-deficit)

取整数 t≥1，0≤a≤t，令 n=2t+a。任取含 2t−a 个 1 的 n 位二进字 s。第 i 步前的位置是 i 加上前 i 位中 1 的个数，i 从 0 起。令 Cᵣ 数 0≤i&lt;n 时位置模 4 为 r 的次数，V 为四个次数的平方和。证明对任意不超过四个次数的自然数 m，V+am≤2t²+a²。并证 V=2t²+a² 当且仅当某个次数为零，且对每组 t,a 存在取等字。

<details><summary>English statement and starting points</summary>

Let t≥1 and 0≤a≤t be integers and set n=2t+a. Take any binary word of length n with 2t−a ones. Before step i the position is i plus the number of ones in the first i digits. Let Cᵣ count indices 0≤i&lt;n with position congruent to r modulo 4. Let V be the sum of the four squared counts. For any natural m no larger than all four counts prove V+am≤2t²+a². Show that V=2t²+a² exactly when one count vanishes, and construct an attaining word for every t,a.

Index the units modulo five by negative powers of two. Even and odd inputs advance by one and two respectively, for total advance 4t. First bound each count on the lifted integer path. Sorting and comparing three prefix sums can retain the cost of the least count. For the converse inspect how a closed path skips a missing residue and try two short blocks. Include both boundary cases and actual attainment. This tests improvements based solely on multiplier congruences. It does not construct a corresponding positive integer cycle.

</details>

**如何着手**　模 5 单位可以用 2 的负幂编号。偶步推进 1，奇步推进 2，总推进量为 4t。先在整数轴上记实际位置，给每个余数的次数作上界。降序排列并比较前三个前缀和，可以保留最小次数的代价。反向沿闭路观察如何越过缺失余数，试用两种短块达到上界。完整交付需覆盖两个端点和实现。这个检验限制仅靠乘数同余能得到的改进，不能凭构造就断言出现相应的正整数圈。

**纸面推导**

在模 5 的单位群里用 $2^{-r}$ 给单位编号，分子除以公共因子后的模 5 关系 $2b_{i+1}\equiv3^{s_i}b_i$ 正好使编号前进 $1+s_i$。这里抽出这项条件，单看一条编号路径。起点编号可整体平移。下述计数按标号，允许重复绕行。

写 $d_i=i+\sum_{j<i}s_j$，则 $d_0=0,d_n=4t$，每次走 1 或 2。$d_0,\ldots,d_{n-1}$ 严格递增且在 $[0,4t)$，所以每个余数出现至多 $t$ 次。把四项降序排为 $x_1,\ldots,x_4$，取 $y=(t,t,a,0)$。$y-x$ 的前三个前缀和分别为
$$
u_1=t-x_1,\quad u_2=2t-x_1-x_2,\quad u_3=x_4 ,
$$
都非负，四项和为零。以 $y+x$ 为权做分部求和，
$$
2t^2+a^2-\sum x_i^2
=\sum_{j=1}^3 u_j(y_j+x_j-y_{j+1}-x_{j+1})
\ge a x_4\ge a m .
$$
$a>0$ 时取等于 $2t^2+a^2$ 必缺一个余数。若 $a=0$，所有步长都是 2，也必缺余数。

反向把一个缺失余数平移成 3，沿闭路径看周期延拓，每个缺失的 3 只能由 2 一步跨到下一个 0，故 0、2 各出现 $t$ 次。0 到 2 可直接一步，也可经 1 走两步。以某个 0 为起点，每次回到 0 的字恰为 $11$ 或 $001$。总长迫使后者有 $a$ 块，其余 $t-a$ 块为前者，访问次数即 $t,a,t,0$。反过来先串 $t-a$ 份 $11$ 再串 $a$ 份 $001$，步数和奇重都符合，且平方和达到上界。这个构造兼容 $a=t$。是否对应真实约分分母 5 还需整圈条件。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let C : ℕ → Finset ℕ → ℕ → ℕ := fun n s r => ((Finset.range n).filter (fun i => (i + ((Finset.range i) ∩ s).card) % 4 = r)).card; let V : ℕ → Finset ℕ → ℕ := fun n s => (Finset.range 4).sum (fun r => (C n s r) ^ 2); ∀ t a : ℕ, 0 < t → a ≤ t → let n := 2*t+a; let z := 2*t^2+a^2; ((∀ s : Finset ℕ, s ⊆ Finset.range n → s.card = 2*t-a → (∀ m : ℕ, (∀ r : ℕ, r < 4 → m ≤ C n s r) → V n s + a*m ≤ z) ∧ ((V n s = z) ↔ (∃ r : ℕ, r < 4 ∧ C n s r = 0))) ∧ (∃ s : Finset ℕ, s ⊆ Finset.range n ∧ s.card = 2*t-a ∧ V n s = z)))
~~~

</details>

## integer-five-inversions

**两种极值块的逆序数、模二十五截距与分母五筛选**　同余判据与计数　[L-collatz-integer-five-inversions](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-integer-five-inversions)

取整数 0&lt;a&lt;t。把 5t 个块排成一行，5a 个为 B=001，其余为 A=11。由 (l,F)=(0,0) 起，读 A 时改为 (l+2,9F+5·2ˡ)，读 B 时改为 (l+3,3F+2^(l+2))。记 L=10t+5a，F 取终值，I 数前 B 后 A 的位置对。证明每种排列都有 F≡5·2ᴸ(3a+2I) 模 25，且 25∣F 当且仅当 I≡a 模 5。若 D=2ᴸ−3^(10t−5a)&gt;0 且 Q=D/gcd(D,F)=5，再证 125∣D 当且仅当 I≡a 模 5。记 M 为全部排列中满足 25∣F 的数量，按 B 的位置集合计数，旋转不取商。写 C 为二项式，证明 5M+C(t,a)=C(5t,5a)+5C(t,a)·1\_{5∣a}。

<details><summary>English statement and starting points</summary>

Take integers 0&lt;a&lt;t. Arrange 5t blocks in a row, with 5a copies of B=001 and the rest A=11. Start at (l,F)=(0,0), updating to (l+2,9F+5·2ˡ) for A and (l+3,3F+2^(l+2)) for B. Write L=10t+5a, let F denote the final value and let I count pairs of positions with B before A. For every arrangement prove F≡5·2ᴸ(3a+2I) modulo 25 and prove that 25∣F exactly when I≡a modulo 5. If D=2ᴸ−3^(10t−5a)&gt;0 and Q=D/gcd(D,F)=5, prove also that 125∣D exactly when I≡a modulo 5. Let M count all arrangements with 25∣F, distinguished by the set of B positions, with no quotient by rotation. With C denoting binomial coefficients, prove 5M+C(t,a)=C(5t,5a)+5C(t,a)·1\_{5∣a}.

Both block multipliers are 1 modulo 5. Divide F by the unit 2ˡ and track the changes in the multipliers modulo 25. Identify how later blocks affect the additive contribution of each B. Find the numerator residue for every arrangement before using Q=5 to transfer divisibility. To count M, group the blocks in consecutive fives and rotate the first mixed group. Account separately for arrangements with no mixed group. The count must cover D≤0 as well. This test can rule out candidate extremal words, but other factors may still obstruct a reduced denominator of five.

</details>

**如何着手**　两种块的乘数模 5 都是 1。先把 F 除以可逆的 2ˡ，逐块跟踪模 25 的乘数增量，找出每个 B 的加项受后续块次序影响的部分。算出全部排列的分子余数，再单独利用 Q=5 传递整除条件。为求 M，可将每五个相邻块分为一组，轮换第一个混合组并另计没有混合组的排列。计数也须覆盖 D≤0 的参数。筛选能排除一部分极值块字，通过此检验仍可能在其他因子上失败。

**纸面推导**

**所有排列的截距。** 每读完一段，$l$ 是已读位长。终值为 $2\cdot 5(t-a)+3\cdot 5a=L$。在模 25 下 $2$ 可逆，可以取 $c=F/2^l$。读入 $A$ 和 $B$ 后，$c$ 的新值分别为
$$
\frac{9c+5}{4}\equiv(1+20)c+20,\qquad
\frac{3c+4}{8}\equiv(1+15)c+13\pmod{25}.
$$
从零出发，每个加数在终值中的贡献等于自身乘以后方所有乘数。两个乘数增量的乘积都被 25 整除，所以只需保留每个后方增量的一次项。来自 $A$ 的 20 不受这些增量影响。来自 $B$ 的 13 每遇一个较晚的 $A$ 多出 $13\cdot20\equiv10$，每遇一个较晚的 $B$ 多出 $13\cdot15\equiv20$。因此
$$
c_{\rm end}\equiv20\cdot5(t-a)+13\cdot5a+10I+20\binom{5a}{2}
\equiv 5(3a+2I)\pmod{25}.
$$
最后一项消失是因为 $5\mid\binom{5a}{2}$。乘回 $2^L$ 得分子同余式。又 $3a+2I\equiv2(I-a)\pmod5$，故 $25\mid F$ 恰当 $I\equiv a\pmod5$。这些结论不要求 $D$ 为正。

**分母五的限制。** 当 $D>0$ 且 $Q=5$ 时，写 $g=\gcd(D,F)$，则 $D=5g$、$F=gb$ 且 $5\nmid b$。于是 $125\mid D$ 等价于 $25\mid g$，也等价于 $25\mid F$。这就给出题设的双向检验。

**标号计数。** 把 $5t$ 个块依次分成 $t$ 组，每组五个。若每组内部同种，有 $\binom ta$ 种排列，且每个先 $B$ 组后 $A$ 组的组对贡献 25，故 $I\equiv0\pmod5$。这一类在 $5\mid a$ 时全部计入 $M$，其余情形均不计入。

对其余排列，把第一个混合组循环左移一格，组外不动。该组仍为第一个混合组。设组内 $B$ 有 $b$ 个，$1\le b\le4$。把组首 $A$ 移到组末使 $I$ 增加 $b$，把组首 $B$ 移到组末使 $I$ 减少 $5-b$。跨组贡献不变。因此每次 $I$ 模 5 都增加 $b$，五次后排列复原，这五次中恰有一次 $I\equiv a\pmod5$。于是
$$
M=\frac{\binom{5t}{5a}-\binom ta}{5}+\binom ta\,\mathbf1_{5\mid a},
$$
整理即得所求。这个计数对全部排列成立。

例如 $t=2,a=1$ 时，$D=2^{25}-3^{15}\equiv25\pmod{125}$。共 252 份标号排列，恰有 50 份满足 $25\mid F$，故这 50 份全被分母五检验排除。其余 202 份只通过这一步。确有可行排列，例如单个 $AB$ 的分子为 $3\cdot5+2^4=31$，分母为 $2^5-3^3=5$。重复五次把两者同乘 $\sum_{j=0}^4 32^{4-j}27^j$，故仍有 $Q=5$。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (∀ t a : ℕ, 0 < a → a < t → let d := 2 ^ (10*t+5*a) - 3 ^ (10*t-5*a); let S := (Finset.range (5*t)).powersetCard (5*a); let F : Finset ℕ → ℕ := fun w => (Nat.rec (motive := fun _ => ℕ × ℕ) (0,0) (fun i v => if i ∈ w then (v.1+3,3*v.2+2^(v.1+2)) else (v.1+2,9*v.2+5*2^v.1)) (5*t)).2; let I : Finset ℕ → ℕ := fun w => w.sum (fun i => ((Finset.range (5*t)).filter (fun j => i < j ∧ j ∉ w)).card); let M := (S.filter (fun w => 25 ∣ F w)).card; (∀ w ∈ S, (F w % 25 = (5 * 2^(10*t+5*a) * (3*a+2*I w)) % 25) ∧ ((25 ∣ F w) ↔ (I w % 5 = a % 5)) ∧ (0 < d → d / Nat.gcd d (F w) = 5 → ((125 ∣ d) ↔ (I w % 5 = a % 5)))) ∧ 5 * M + Nat.choose t a = Nat.choose (5*t) (5*a) + (if 5 ∣ a then 5*Nat.choose t a else 0))
~~~

</details>

## integer-divisor-budget

**逐约数分配弧长和奇重预算的全表上界**　数学推导　[L-collatz-integer-divisor-budget](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-integer-divisor-budget)

取长 n≥1 的循环二进字，位置从 0 起，含 K≥1 个 1，要求 D=2ⁿ−3ᴷ&gt;0。对从 i 起的 n 位，令 Fᵢ 为每个 1 所在相对位置 t 的 2ᵗ·3ʲ 之和，j 数这 n 位中严格晚于 t 的 1。令 Q=D/gcd(D,F₀)，R 为 F₀ 至 Fₙ₋₁ 的去重集，p=|R|。对 R 中有序对 u,v 累加 gcd(D,|u−v|) 得 E，含对角。记 g=D/Q，k 为前 p 位的 1 数。对 Q 的每个正约数 a 选整数 Aₐ,Cₐ&gt;0，Bₐ≥0。要求每对整数 1≤l≤p、0≤w≤l 若有 2ˡ≡3ʷ 模 a，就有 Cₐ≤Aₐl+Bₐw。置 Lₐ=min(p,⌊(Aₐp+Bₐk)/Cₐ⌋)。证明所有 Lₐ≥1，且 E≤g∑\_{a∣Q}φ(a)[⌊p/Lₐ⌋Lₐ²+(p mod Lₐ)²]，φ 为欧拉函数。

<details><summary>English statement and starting points</summary>

Take a cyclic binary word of length n≥1 with K≥1 ones and D=2ⁿ−3ᴷ&gt;0. In the n digits starting at i, let Fᵢ be the sum of 2ᵗ·3ʲ over positions t occupied by ones, with positions numbered from zero and j the number of later ones in those n digits. Put Q=D/gcd(D,F₀), let R be the set of distinct values among F₀ through Fₙ₋₁ and write p=|R|. Sum gcd(D,|u−v|) over ordered pairs u,v from R to obtain E, including the diagonal. Let g=D/Q and let k count the ones in the first p digits. For each positive divisor a of Q choose integers Aₐ,Cₐ&gt;0 and Bₐ≥0. For all integers 1≤l≤p and 0≤w≤l require Cₐ≤Aₐl+Bₐw whenever 2ˡ≡3ʷ modulo a. Set Lₐ=min(p,⌊(Aₐp+Bₐk)/Cₐ⌋). Prove that every Lₐ≥1 and E≤g∑\_{a∣Q}φ(a)[⌊p/Lₐ⌋Lₐ²+(p mod Lₐ)²], where φ is the Euler totient function.

Extract the common factor g before expanding each remaining gcd in totients. Fix a divisor and connect successive visits to one class in cyclic order within the first p labels. A singleton still travels a full turn. Summing lengths and weights controls the class size. Keep the squared remainder when packing p labels under the cap. Check that 11100 permits a bound of 61. Counting only congruences modulo Q would discard other contributions. Each divisor can use its own costs, without asserting simultaneous attainment.

</details>

**如何着手**　先提取旋转分子共有的因子 g，再对剩余的最大公因数展开欧拉函数和。固定一个约数，依次连接同一余类在前 p 个标号内的相邻出现，单点组也走满一周。将长度和奇重同时相加可以限制该组大小。按上限分配 p 个标号时须保留余格平方。用 11100 检查能否还原 61。只计模 Q 的同余对会丢掉其他约数的贡献。这个工具允许逐级选代价，未断言各级极值可同时达到。

**纸面推导**

对 $a\mid Q$，按 $b_i\bmod a$ 给前 $p$ 个位置分组，设各组大小为 $m_r(a)$。由 $\sum_{a\mid z}\varphi(a)=z$ 和前言，
$$
E=g\sum_{a\mid Q}\varphi(a)\sum_{r=0}^{a-1}m_r(a)^2 .
$$
因子恒等式可由将 $1/z,\ldots,z/z$ 按约分后的分母分类得到。这里 $z=\gcd(Q,|b_i-b_j|)$ 总为正，差为零也适用。

固定一个 $a$。整圈的 $l=p,w=k$ 已满足 $2^l\equiv3^w\pmod a$，故 $A_ap+B_ak\ge C_a$，从而 $L_a\ge1$。在任意非空组内依环序连相继标号，单点组取全周。每条弧 $l,w$ 都符合题设同余，因为两端 $b_i$ 同余且是单位。所有这些弧的长度之和为 $p$，奇重之和为 $k$。于是
$$
m_r(a)C_a\le A_ap+B_ak,\qquad m_r(a)\le L_a .
$$
在总和 $p$、每格不超过 $L_a$ 的非负整数分配中，从一对未满正格的小者搬给大者，直至一格清零或另一格满额，平方和只增不减。这一步使未满正格的数目减少。最后恰有 $\lfloor p/L_a\rfloor$ 个满格，以及至多一个非零余格，给出题中各项。乘以非负权并相加即证。

例如字 $11100$ 有 $p=5,k=3,g=1,Q=5$。对 $a=1$ 取 $(A,B,C)=(1,0,1)$，对 $a=5$ 取 $(1,1,4)$，后者来自 $l+w$ 为 4 的倍数。两级上界分别是 25 和 9，故 $E\le25+4\cdot9=61$，在该字上取等。若只付长度而允许所有 2 步弧，部分模数可能损失对奇重预算的利用。不同级的最优分组未必可同时实现。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let U : ℕ → Finset ℕ → ℕ → Finset ℕ := fun n s i => (Finset.range n).filter (fun j => (i + j) % n ∈ s); let F : ℕ → Finset ℕ → ℕ → ℕ := fun n s i => (U n s i).sum (fun t => 2 ^ t * 3 ^ ((U n s i).filter (fun j => t < j)).card); let D : ℕ → Finset ℕ → ℕ := fun n s => 2 ^ n - 3 ^ s.card; let R : ℕ → Finset ℕ → Finset ℕ := fun n s => (Finset.range n).image (F n s); let E : ℕ → Finset ℕ → ℕ := fun d r => r.sum (fun u => r.sum (fun v => Nat.gcd d ((u - v) + (v - u)))); ∀ (n : ℕ) (s : Finset ℕ), 0 < n → s ⊆ Finset.range n → 0 < s.card → 3 ^ s.card < 2 ^ n → let d := D n s; let p := (R n s).card; let q := d / Nat.gcd d (F n s 0); let g := Nat.gcd d (F n s 0); let k := ((Finset.range p) ∩ s).card; ∀ A B C : ℕ → ℕ, (∀ a ∈ Nat.divisors q, 0 < A a ∧ 0 < C a ∧ (∀ l w : ℕ, 1 ≤ l → l ≤ p → w ≤ l → 2^l % a = 3^w % a → C a ≤ A a * l + B a * w)) → let L : ℕ → ℕ := fun a => min p ((A a * p + B a * k) / C a); (∀ a ∈ Nat.divisors q, 0 < L a) ∧ E d (R n s) ≤ g * (Nat.divisors q).sum (fun a => Nat.totient a * ((p / L a) * (L a)^2 + (p % L a)^2)))
~~~

</details>

## integer-sliding-gcd

**任意中心的公因数和与短弧加权误差**　数学推导　[L-collatz-integer-sliding-gcd](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-integer-sliding-gcd)

取长 n≥1 的循环二进字，位置从 0 起，含 K≥1 个 1，要求 D=2ⁿ−3ᴷ&gt;0。对从 i 起的 n 位，令 Fᵢ 为每个 1 所在相对位置 t 的 2ᵗ·3ʲ 之和，j 数这 n 位中严格晚于 t 的 1。写 g=gcd(D,F₀)，Q=D/g，R 为 F₀ 至 Fₙ₋₁ 的去重集，p=|R|。任取整数 c≥0、h≥1，令 Z=∑\_{v∈R}gcd(D,|c−v|)。写 W(i,l) 为从 i 起 l 位的 1 数，允许多次绕行。置 G(i,l)=gcd(Q,|2ˡ−3^W(i,l)|)，B=∑\_{l=1}^{h−1}(h−l)∑\_{i=0}^{p−1}G(i,l)。证明 hZ≤Dp+gB 且 4hZ+g·2^(h+3)·p≤[4D+g(3^(h+1)+2h+5)]p。

<details><summary>English statement and starting points</summary>

Take a cyclic binary word of length n≥1 with K≥1 ones and D=2ⁿ−3ᴷ&gt;0. In the n digits starting at i, let Fᵢ be the sum of 2ᵗ·3ʲ over positions t occupied by ones, with positions numbered from zero and j the number of later ones in those n digits. Write g=gcd(D,F₀), Q=D/g, R for the distinct values among F₀ through Fₙ₋₁ and p=|R|. For integers c≥0 and h≥1 let Z=∑\_{v∈R}gcd(D,|c−v|). Write W(i,l) for the number of ones in l digits starting at i, allowing multiple turns. Put G(i,l)=gcd(Q,|2ˡ−3^W(i,l)|) and B=∑\_{l=1}^{h−1}(h−l)∑\_{i=0}^{p−1}G(i,l). Prove hZ≤Dp+gB and 4hZ+g·2^(h+3)·p≤[4D+g(3^(h+1)+2h+5)]p.

Divide the gcds from c to the numerators by D to obtain numbers in [0,1]. Use the lcm of two gcds to control the corresponding product. In a window of h positions, try bounding the sum of the entries minus the sum of products over unordered pairs of positions by 1. Slide the window and count the multiplicity of each arc length. For the explicit estimate compare the two extreme weights 0 and l. Treat arbitrary centres and windows spanning several turns. The word 10 tests the error coefficient. Summing over centres in the table gives decay at large denominators while leaving least periods at denominator one unresolved.

</details>

**如何着手**　把从 c 到各个分子的公因数除以 D，得到 [0,1] 内的数。用两个公因数的最小公倍数控制对应两项的乘积。对连续 h 项，先尝试证明其和减去所有无序位置对的乘积和至多为 1，再平移窗口，核清每种弧长的重数。求显式界时比较奇重为 0 和为 l 的两个端点。须覆盖任意中心和多次绕行。字 10 可检验误差系数。对表内中心求和给出大分母衰减，仍不限制分母为一的最短周期。

**纸面推导**

**旋转与位移。** 写 $s_i$ 为按模 $n$ 延拓的字位。直接移动切口得 $2F_{i+1}=3^{s_i}F_i+s_iD$。因 $\gcd(D,6)=1$，各 $\gcd(D,F_i)$ 同为 $g$，且 $F_i$ 的奇偶性给出 $s_i$。因此相同的分子有相同的后继。设第一次正返回 $F_0$ 的时刻为 $j$，它存在，因为 $F_n=F_0$。若 $0\le u<v<j$ 而 $F_u=F_v$，向前同推 $j-v$ 步即得更早的正返回。因此前 $j$ 项互异，以后按周期 $j$ 重复，故 $j=p$。对任意 $l\ge0$，逐步递推给出
$$
2^l(F_{i+l}-F_i)\equiv (3^{W(i,l)}-2^l)F_i\pmod D.
$$
因 $F_i/g$ 与 $Q$ 互素，取公因数得到 $\gcd(D,|F_i-F_{i+l}|)=gG(i,l)$。跨过多个周期也成立。

**按位置对计一次。** 令 $d_i=\gcd(D,|c-F_i|)$，$z_i=d_i/D\in(0,1]$。两个 $d_i,d_j$ 的最小公倍数整除 $D$，最大公因数整除 $D$ 和 $F_i-F_j$。利用两者之积等于 $d_i d_j$ 得
$$
z_i z_{i+l}\le\frac{\gcd(D,|F_i-F_{i+l}|)}D=\frac{G(i,l)}Q.
$$
中心无需属于 $R$ 或是 $g$ 的倍数。

对 $[0,1]$ 内的任意有限列，令 $x$ 为项之和，$S$ 为不同位置组成的无序对的乘积和。归纳证 $x-S\le1$。空列成立，加入一项 $z$ 后新差为 $x-S+z(1-x)$。若 $x\ge1$，差不增。若 $x\le1$，由 $S\ge0$ 和 $z\le1$，新差至多为 $x+1-x=1$。将其用于每个连续 $h$ 项的窗口，得到
$$
\sum_{u=0}^{h-1}z_{i+u}\le1+\sum_{0\le u<v<h}z_{i+u}z_{i+v}.
$$
对 $0\le i<p$ 求和，左边为 $hZ/D$。给定 $l=v-u$，有 $h-l$ 种位置对，平移 $u$ 只重排一个周期的内和。由乘积界得
$$
hZ/D\le p+\frac1Q\sum_{l=1}^{h-1}(h-l)\sum_{i=0}^{p-1}G(i,l)=p+B/Q .
$$
这给出第一式。即使 $h>p$，重复标号仍对应不同的窗内位置。$h=1$ 时没有位置对。

**显式误差。** 对 $l\ge1$，$2^l$ 为偶数而 $3^{W(i,l)}$ 为奇数，差非零。由于 $0\le W(i,l)\le l$，
$$
G(i,l)\le\max(2^l-1,3^l-2^l)=3^l-2^l .
$$
这里 $3^l+1\ge2\cdot2^l$ 可由 $3^l=(1+2)^l$ 与 $2^l=(1+1)^l$ 逐项比较，所有正次项的贡献至少翻倍。对 $b=2,3$，将等比和按前缀相加得到
$$
\sum_{l=1}^{h-1}(h-l)b^l
=\sum_{j=1}^{h-1}\frac{b^{j+1}-b}{b-1}
=\frac{b^{h+1}-hb^2+(h-1)b}{(b-1)^2}.
$$
两式相减得 $4B\le p(3^{h+1}+2h+5-2^{h+3})$，代入第一式即证第二式。

**系数与用途。** 字 $10$ 给 $D=g=1$、$R=\{1,2\}$。取 $h=2$ 和任意 $c$，有 $Z=2,B=2$，两式同时取等。因此固定主项 $Dp$ 时，第一式中 $gB$ 的统一系数不能再降。

作为大分母推论（integer-large），令 $E$ 为 $Z$ 对所有 $c\in R$ 的和。由 $2^{h+3}\ge8(h+1)$ 得到
$$
\frac{hE}{Dp^2}\le1+\frac{3^{h+1}+2h+5-2^{h+3}}{4Q}
\le1+\frac{3^{h+1}-6h-3}{4Q}.
$$
若 $Q\ge h^2 3^h$，则右端至多 $1+3/(4h^2)<2$。当 $n\ge3$ 且字中只有一个 1 时，$Q=2^n-3$、$p=n$，只计对角即有 $E/(Dp^2)\ge1/n$。因而全体字上的一致界无法改成 $o(1/\log Q)$。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let U : ℕ → Finset ℕ → ℕ → Finset ℕ := fun n s i => (Finset.range n).filter (fun j => (i + j) % n ∈ s); let F : ℕ → Finset ℕ → ℕ → ℕ := fun n s i => (U n s i).sum (fun t => 2 ^ t * 3 ^ ((U n s i).filter (fun j => t < j)).card); let D : ℕ → Finset ℕ → ℕ := fun n s => 2 ^ n - 3 ^ s.card; let R : ℕ → Finset ℕ → Finset ℕ := fun n s => (Finset.range n).image (F n s); ∀ (n : ℕ) (s : Finset ℕ), 0 < n → s ⊆ Finset.range n → 0 < s.card → 3 ^ s.card < 2 ^ n → let d := D n s; let p := (R n s).card; let q := d / Nat.gcd d (F n s 0); let g := Nat.gcd d (F n s 0); let W : ℕ → ℕ → ℕ := fun i l => ((Finset.range l).filter (fun j => (i+j) % n ∈ s)).card; let G : ℕ → ℕ → ℕ := fun i l => Nat.gcd q ((2^l - 3^(W i l)) + (3^(W i l) - 2^l)); ∀ c h : ℕ, 0 < h → let Z := (R n s).sum (fun v => Nat.gcd d ((c-v)+(v-c))); let B := ((Finset.range h).erase 0).sum (fun l => (h-l) * (Finset.range p).sum (fun i => G i l)); h*Z ≤ d*p+g*B ∧ 4*h*Z+g*2^(h+3)*p ≤ (4*d+g*(3^(h+1)+2*h+5))*p)
~~~

</details>

## integer-completion-count

**固定缺口的多种补法与约分分母总和**　数学推导　[L-collatz-integer-completion-count](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-integer-completion-count)

取 n 位二进字，固定长 n−l 的末段，含 b 个 1。前 l 位可选自任意 m 份互异的填法，各含 w 个 1，0≤w≤l≤n。假定 w+b&gt;0 且 D=2ⁿ−3^(w+b)&gt;0。每份全字的 F 为所有 1 的 2ᵗ·3ʲ 之和，t 是从 0 起的位置，j 是在它之后的 1 数。写 Q=D/gcd(D,F)，L=(3ʷ−2ʷ)(2^(l−w)−1)。证明 D(m−1)³≤L(∑Q−1)²，其中求和遍历所选填法。若所有 Q≤自然数 q，另证 D(m−1)≤Lq²。允许空族，两处减 1 均在零处截断。

<details><summary>English statement and starting points</summary>

Fix the final n−l digits of a binary word of length n, with b ones in that suffix. Choose any family of m distinct fillings of the first l digits, each with w ones, where 0≤w≤l≤n. Assume w+b&gt;0 and D=2ⁿ−3^(w+b)&gt;0. For each full word sum 2ᵗ·3ʲ over its ones to obtain F, where t is the position from zero and j counts later ones. Write Q=D/gcd(D,F) and L=(3ʷ−2ʷ)(2^(l−w)−1). Prove D(m−1)³≤L(∑Q−1)² with the sum over the family. If every Q≤q for a natural q, also prove D(m−1)≤Lq². Allow the empty family and truncate subtraction at zero.

Use the affine concatenation formula. Keeping the suffix fixed scales differences of prefix numerators by a power of three. Find the exact range of those numerators and prove injectivity at fixed length and weight. Order all fillings and retain both denominators in each adjacent gap. The sum bound needs endpoint contributions as well as gap estimates. A bound involving only the maximum denominator does not give both claims. Check equality with 10 and 01. The result limits the number of completions at a fixed gap without asserting existence of an integer cycle.

</details>

**如何着手**　从仿射截距的拼接式出发，固定末段以后，前段局部分子之间的差只会多乘一个 3 的幂。先确定这些局部分子的准确区间，再说明等长等重时不会重值。依大小连接相邻填法，保留各自的约分分母。要得到总和界须同时顾及两个端点，仅限制最大分母不足以完成。可用 10 与 01 检查取等。结论限制给定缺口内的候选数，不保证有任何候选对应正整数圈。

**纸面推导**

把一份前段的局部仿射分子写为
$$
f(u)=\sum_{j=0}^{w-1} 2^{t_j}3^{w-1-j},\qquad t_0<\cdots<t_{w-1}.
$$
由 $j\le t_j\le l-w+j$，它介于 $3^w-2^w$ 和 $2^{l-w}(3^w-2^w)$ 之间，区间宽度恰为 $L$。在给定长度和奇重时，$f$ 唯一确定前段。它的奇偶给出首位。首位为 1 时先减 $3^{w-1}$ 再除以 2，同时把剩余奇重减一。首位为 0 时直接除以 2。不断重复即可。$w=0$ 和 $w=l$ 时只有一个选择。

记所选前段的局部分子按严格递增顺序为 $f_1,\ldots,f_m$，相应分母为 $q_1,\ldots,q_m$。$m\le1$ 时由非负性即得。末段不变，全字分子为 $3^b f_j+c$，其中 $b$ 是末段奇重，$c$ 固定。因此
$$
D\mid\operatorname{lcm}(q_j,q_{j+1})\,3^b(f_{j+1}-f_j).
$$
由 $D$ 与 3 互素，以及相邻差为正，可得
$$
L\ge\sum_{j=1}^{m-1}(f_{j+1}-f_j)
\ge D\sum_{j=1}^{m-1}\frac1{q_j q_{j+1}} .
$$
若所有 $q_j\le q$，直接给出第二条界。对变化的分母，令 $x_j=\sqrt{q_jq_{j+1}}>0$。由均值不等式，
$$
\sum_{j=1}^{m-1}x_j\le\sum_{j=1}^m q_j-(q_1+q_m)/2\le\sum_{j=1}^m q_j-1.
$$
两次 Cauchy 给
$$
(m-1)^2\le(\sum x_j)(\sum 1/x_j),\quad
(\sum1/x_j)^2\le(m-1)\sum1/x_j^2 .
$$
故 $D(m-1)^3\le L(\sum q_j-1)^2$。自然数截断只影响空族，已单独处理。

一个边界例是 $n=l=2,w=1$，取两字 $10,01$。有 $D=L=1,m=2$，两个分母都为 1，在 $q=1$ 时两式同时取等。一般地若 $Lq^2<D$，则固定其余位后，分母不超过 $q$ 的填法至多一种。这里先固定缺口位置，相同总奇重的旋转可把任一指定循环弧移到开头。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let U : ℕ → Finset ℕ → ℕ → Finset ℕ := fun n s i => (Finset.range n).filter (fun j => (i + j) % n ∈ s); let F : ℕ → Finset ℕ → ℕ → ℕ := fun n s i => (U n s i).sum (fun t => 2 ^ t * 3 ^ ((U n s i).filter (fun j => t < j)).card); let D : ℕ → Finset ℕ → ℕ := fun n s => 2 ^ n - 3 ^ s.card; let R : ℕ → Finset ℕ → Finset ℕ := fun n s => (Finset.range n).image (F n s); ∀ (n l w : ℕ) (t : Finset ℕ) (H : Finset (Finset ℕ)), l ≤ n → w ≤ l → t ⊆ Finset.range n → (∀ i ∈ t, l ≤ i) → 0 < w+t.card → 3^(w+t.card) < 2^n → (∀ u ∈ H, u ⊆ Finset.range l ∧ u.card = w) → let d : ℕ := 2^n - 3^(w+t.card); let Q : Finset ℕ → ℕ := fun u => d / Nat.gcd d (F n (u ∪ t) 0); let L : ℕ := (3^w - 2^w) * (2^(l-w) - 1); let m := H.card; d * (m - 1)^3 ≤ L * (H.sum Q - 1)^2 ∧ (∀ q : ℕ, (∀ u ∈ H, Q u ≤ q) → d * (m - 1) ≤ L * q^2))
~~~

</details>

## integer-prime-witness

**单一素因子上界与中间公因数造成的定量损失**　上界与取等条件　[L-collatz-integer-prime-witness](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-integer-prime-witness)

取长 n≥1 的循环二进字，位置从 0 起，含 K≥1 个 1，要求 D=2ⁿ−3ᴷ&gt;0。对从 i 起的 n 位，令 Fᵢ 为每个 1 所在相对位置 t 的 2ᵗ·3ʲ 之和，j 数这 n 位中严格晚于 t 的 1。令 g=gcd(D,F₀)，Q=D/g&gt;1，R 为 F₀ 至 Fₙ₋₁ 的去重集，p=|R|。对 R 中含对角的有序对 u,v，记 H(u,v)=gcd(D,|u−v|)，E 为 H 的总和，M 为满足 g&lt;H(u,v)&lt;D 的有序对数量。W(i,h) 数从 i 起 h 位的 1。N(a) 数满足 2ʰ≡3^W(i,h) 模 a 的 0≤i,h&lt;p。记 r 为 Q 的不同素因子数，φ 为欧拉函数。证明存在 Q 的素因子 a，使 N(a) 在这些素因子中最大，并且令 U=g[p²+(Q−1)N(a)]，有 rE+gφ(Q)M≤rU，且 E=U 当且仅当 M=0。再证对该 a，若非负整数 h,x,y 满足 x&lt;y 且 2ʰ≡3ˣ≡3ʸ 模 a，则 y≥x+3，且 y=x+3 时 a=13 并有 4∣h。

<details><summary>English statement and starting points</summary>

Take a cyclic binary word of length n≥1 with K≥1 ones and D=2ⁿ−3ᴷ&gt;0. In the n digits starting at i, let Fᵢ be the sum of 2ᵗ·3ʲ over positions t occupied by ones, with positions numbered from zero and j the number of later ones in those n digits. Put g=gcd(D,F₀) and assume Q=D/g&gt;1. Write R for the set of distinct values among F₀ through Fₙ₋₁ and p=|R|. For ordered pairs u,v from R, including the diagonal, put H(u,v)=gcd(D,|u−v|). Let E be the sum of H and M the number of pairs with g&lt;H(u,v)&lt;D. Write W(i,h) for the number of ones in h digits starting at i. Let N(a) count pairs 0≤i,h&lt;p satisfying 2ʰ≡3^W(i,h) modulo a. Write r for the number of distinct prime divisors of Q and φ for the Euler totient. Prove that there is a prime divisor a of Q maximizing N(a) over these primes such that, with U=g[p²+(Q−1)N(a)], one has rE+gφ(Q)M≤rU and E=U exactly when M=0. For this a also prove that nonnegative integers h,x,y with x&lt;y and 2ʰ≡3ˣ≡3ʸ modulo a satisfy y≥x+3, with y=x+3 forcing a=13 and 4∣h.

Label ordered pairs by their start and displacement. Divide each gcd by g and expand it as a sum of Euler totients. Keep the term for Q in U−E. For each prime divisor, count pairs equal modulo that prime but unequal modulo Q. An intermediate pair may occur for several primes, so check the direction of the covering inequality. Use 11010010 to distinguish equality in the strengthened estimate from E=U. Finally examine the spacing of weights accepted at one displacement by the chosen prime. The estimate measures the loss from replacing all divisors by one prime shared across all lengths.

</details>

**如何着手**　先按起点和位移给有序对编号，将每对公因数除以 g 后展开为欧拉函数之和。在 U−E 中单独保留模 Q 的一项，逐个素因子统计在该素数下相等而模 Q 不等的对。一个中间对可能落入多个集合，须检查覆盖给出的不等号方向。用 11010010 区分新界取等和 E=U。最后检查同一位移能被选中素数接受的奇重间隔。结果量化用单个素因子代替全部约数的损失，不能只按每个长度各自挑素数。

**纸面推导**

**由位移转到有序对。** 把字位 $s_i$ 按模 $n$ 延拓。移动切口有 $2F_{i+1}=3^{s_i}F_i+s_iD$。由 $\gcd(D,6)=1$，各 $\gcd(D,F_i)$ 都为 $g$。$F_i$ 的奇偶性确定当前位，因而相同分子有相同后继。第一次正返回 $F_0$ 的时刻至多为 $n$。此前各分子互异，否则把重复的一对向前同推，直到后一项抵达该时刻，会得到更早的正返回。因此这个时刻等于 $p$，去重表可按 $0\le i<p$ 编号并以 $p$ 为周期延拓。

令 $b_i=F_i/g$，则 $\gcd(b_i,Q)=1$。沿 $h$ 步递推有
$$
2^h b_{i+h}\equiv 3^{W(i,h)}b_i\pmod Q .
$$
给定 $c\mid Q$，因 $2$ 和 $b_i$ 都是模 $c$ 的单位，$2^h\equiv3^{W(i,h)}\pmod c$ 恰当 $c\mid b_{i+h}-b_i$。每对 $i,j$ 唯一对应 $0\le h<p$ 满足 $i+h\equiv j\pmod p$。记
$$
f_{ij}=H(F_i,F_j)/g=\gcd(Q,|b_i-b_j|),\qquad
S_c=\{(i,j):0\le i,j<p,\ c\mid f_{ij}\}.
$$
则 $N(c)=|S_c|$，含位移零的所有对角项，且 $M$ 正是 $1<f_{ij}<Q$ 的有序对数量。

**大模数项控制缺口。** $Q>1$ 的不同素因子组成非空有限集 $P$，$|P|=r$。取 $a\in P$ 使 $N(a)$ 最大。对任意 $c\mid Q,c>1$，选素数 $b\mid c$ 即有 $S_c\subseteq S_b$，故 $N(c)\le N(a)$。由 $\sum_{c\mid m}\varphi(c)=m$，对每个正整数 $f_{ij}$ 展开并交换有限求和，得
$$
E/g=p^2+\sum_{c\mid Q,\ c>1}\varphi(c)N(c).
$$
非平凡权之和为 $Q-1$。于是
$$
U-E=g\sum_{c\mid Q,\ c>1}\varphi(c)\bigl(N(a)-N(c)\bigr)
\ge g\varphi(Q)\bigl(N(a)-N(Q)\bigr).
$$
这里只保留了一个非负项。每个中间对的 $f_{ij}$ 至少有一个素因子，且 $Q\nmid f_{ij}$。反之 $S_b\setminus S_Q$ 中的每对都是中间对。由于 $S_Q\subseteq S_b$，取并集再用各集合大小的和作界，得
$$
M=\left|\bigcup_{b\in P}(S_b\setminus S_Q)\right|
\le\sum_{b\in P}(N(b)-N(Q))
\le r(N(a)-N(Q)).
$$
两式合并即 $rE+g\varphi(Q)M\le rU$。因 $r,g,\varphi(Q)>0$，有 $E\le U$，且 $E=U$ 强迫 $M=0$。若 $M=0$，则 $f_{ij}$ 只有 $1,Q$ 两种可能，所以所有 $c\mid Q,c>1$ 都有 $S_c=S_Q$，缺口展开的每一项均为零，得到逆向。

**同一位移的奇重间隔。** $a$ 与 6 互素。若 $x<y$ 且 $2^h\equiv3^x\equiv3^y\pmod a$，消去 $3^x$ 得 $a\mid3^{y-x}-1$。差为 1、2 时右侧为 2、8，均无奇素因子。若差为 3，则 $a\mid26$，故 $a=13$。模 13 有 $2^4\equiv3$、$2^6\equiv-1$，所以 2 的阶整除 12 且不整除 4 或 6，只能是 12。于是 $h\equiv4x\pmod{12}$，从而 $4\mid h$。

**两种等号。** 字 $11010010$ 给 $D=175$，旋转分子依次为
$$
133,\ 287,\ 518,\ 259,\ 476,\ 238,\ 119,\ 266 .
$$
故 $g=7,Q=25,p=8$。除以 7 后模 25 的八个值互异，模 5 各非空组大小为 $3,2,2,1$。因而 $N(5)=18,N(25)=8,M=10$，并有
$$
E/g=64+4\cdot18+20\cdot8=296,\qquad U/g=64+24\cdot18=496 .
$$
这里 $r=1$，故 $r(U-E)/g=200=\varphi(25)M$。新不等式取等时原上界仍可有严格损失。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let U : ℕ → Finset ℕ → ℕ → Finset ℕ := fun n s i => (Finset.range n).filter (fun j => (i + j) % n ∈ s); let F : ℕ → Finset ℕ → ℕ → ℕ := fun n s i => (U n s i).sum (fun t => 2 ^ t * 3 ^ ((U n s i).filter (fun j => t < j)).card); let D : ℕ → Finset ℕ → ℕ := fun n s => 2 ^ n - 3 ^ s.card; let R : ℕ → Finset ℕ → Finset ℕ := fun n s => (Finset.range n).image (F n s); let E : ℕ → Finset ℕ → ℕ := fun d r => r.sum (fun u => r.sum (fun v => Nat.gcd d ((u - v) + (v - u)))); ∀ (n : ℕ) (s : Finset ℕ), 0 < n → s ⊆ Finset.range n → 0 < s.card → 3 ^ s.card < 2 ^ n → let d := D n s; let p := (R n s).card; let q := d / Nat.gcd d (F n s 0); 1 < q → let g := Nat.gcd d (F n s 0); let W : ℕ → ℕ → ℕ := fun i h => ((Finset.range h).filter (fun j => (i+j) % n ∈ s)).card; let N : ℕ → ℕ := fun a => (Finset.range p).sum (fun h => ((Finset.range p).filter (fun i => 2^h % a = 3^(W i h) % a)).card); let r := ((Nat.divisors q).filter (fun b => Nat.Prime b)).card; let H : ℕ → ℕ → ℕ := fun u v => Nat.gcd d ((u-v)+(v-u)); let M := (R n s).sum (fun u => ((R n s).filter (fun v => g < H u v ∧ H u v < d)).card); ∃ a : ℕ, Nat.Prime a ∧ a ∣ q ∧ (∀ b : ℕ, Nat.Prime b → b ∣ q → N b ≤ N a) ∧ (let A := g * (p^2 + (q-1)*N a); r * E d (R n s) + g * Nat.totient q * M ≤ r * A ∧ ((E d (R n s) = A) ↔ (M = 0))) ∧ (∀ h x y : ℕ, x < y → 2^h % a = 3^x % a → 2^h % a = 3^y % a → x+3 ≤ y ∧ (y = x+3 → (a = 13 ∧ 4 ∣ h))))
~~~

</details>
