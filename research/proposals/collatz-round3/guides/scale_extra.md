# 高处的有理校正、会合时间和稀疏高度窗

[全辑索引](../README.md)

本页列出数学题面和研究提示。折叠的 Lean 部分是需要证明的命题类型。条件定理只证明显式前提下的结论。

- [高处乘法校正与分母限制下的轨道重复](#scale-rational-correction)　等价定理
- [高路会合的时间差与分母的 2 幂因子](#scale-merge-budget)　等价定理
- [只在稀疏高度窗检查分母也能判定轨道重复和周期有界](#scale-sparse-windows)　等价定理

在正整数上，偶输入取 $T(x)=x/2,\ c(x)=1$，奇输入取 $T(x)=(3x+1)/2,\ c(x)=3$。固定正整数 $H$，称 $x\ge H$ 为高点，只保留两端均高的边。希望在这些边上找到正有理值 $V$，使
$$
2V(Tx)=c(x)V(x).
$$
这要求奇步中的加项由改变坐标精确消除。首题要求 $V(x)/x$ 同时落在 $[1,1+\varepsilon]$ 内。第二题增加对最简分母中 2 的幂次的限制，得到任意两支高路的会合时间条件。第三题删去相对误差要求，把分母检验缩到任意晚的一批高度窗。各题只证明等价关系。周期点集有界称为 $F_3$，全体正轨道最终重复还允许多个不同的周期。这里没有证明这些断言，更没有把重复限定为到达 1。

**一个分支的例子。** 取 $H=10$，有 $13\to20\to10$ 及 $40\to20$，而 $10\to5$ 不保留。在所列点上取 $V(10)=10$，反推得到 $V(20)=20,\ V(13)=40/3,\ V(40)=40$。改取 $V(10)=81/8$，反推得到 $V(20)=81/4,\ V(13)=27/2,\ V(40)=81/2$。两次都满足所列边上的精确方程。第二次从 13 到 10，分母的 2 幂因子从 2 变到 8。这只说明局部赋值怎样传播。

前两题都先给定 $\varepsilon$，再要求每个充分大的 $H$ 各有一个 $V$。第三题只取一对 $H,V$，以后所有入选窗口都用它，不能逐窗改换校正。

## scale-rational-correction

**高处乘法校正与分母限制下的轨道重复**　等价定理　[L-collatz-scale-rational-correction](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-scale-rational-correction)

正整数上，偶数 x 取 T(x)=x/2、c(x)=1，奇数 x 取 T(x)=(3x+1)/2、c(x)=3。对每个实数 ε&gt;0 及所有充分大的正整数 H，要求存在定义在整数 x≥H 上的有理值函数 V，满足 x≤V(x)≤(1+ε)x，且只要 T(x)≥H 就有 2V(T(x))=c(x)V(x)。证明这一要求等价于全体正周期点有共同上界。再证明，若额外要求各 V(x) 的最简正分母为奇数，或额外要求它是 3 的非负整数次幂，则这两种加强各自等价于正周期点有共同上界且每个正整数起点的轨道都在某两个不同时刻取相同值。

<details><summary>English statement and starting points</summary>

For positive integers x put (Tx,c(x))=(x/2,1) for even x and ((3x+1)/2,3) for odd x. For every real ε&gt;0 and all sufficiently large integers H≥1 require V on integers x≥H with rational values x≤V(x)≤(1+ε)x and 2V(Tx)=c(x)V(x) whenever Tx≥H. Prove this is equivalent to boundedness of all positive periodic points. Then require all reduced positive denominators to be odd, or require them all to be powers of 3, including 1. Prove that each stronger condition is equivalent to boundedness of all positive periodic points together with every positive orbit taking the same value at two distinct times.

Eliminating the additive term at odd steps requires control of the accumulated relative error. Use fixed-length parity words to count visits by a simple segment to each dyadic interval. Separate paths that exit the high region from those that could stay there forever. In the latter case account for every branch that joins the path. Choose initial values to keep all errors within bounds and all values rational. Prove both directions under each denominator restriction and distinguish the effects of a cycle and an infinite path without repetitions. These equivalences do not settle boundedness or show that all orbits reach 1.

</details>

**如何着手**　奇步含一个加项，把它从乘法关系里消去需要控制沿途累积的相对误差。先用定长奇偶字估计无重复段在每个二进区间的点数，再区分会跌出高处的轨道和可能一直留在高处的轨道。后者须同时处理从别处分支汇入的所有点。尤其要说明初值怎样选取，才能保证所有相对误差都合格，并且每个函数值都是有理数。请给出两方向及两种分母限制的证明，并说明绕圈和无限不重复行走对分母的影响有何区别。判据本身不确定周期点是否有界，也不保证每条轨道到达 1。

**纸面推导**

**无重复段的倒数和。** 写 $\lg=\log_2$。对任一有限无重复正整数轨道段，令 $P_h$ 为段中不超过 $2^h$ 的点数，含两端。$P_0\le1$。给定 $h\ge1$，从这些点中去掉段内余步不足 $h$ 的至多 $h$ 个。每个余点 $u$ 在接下来 $h$ 步有 $w$ 个奇输入。逐步展开得
$$
2^h T^h u\le 3^w(u+2^h-1),
$$
因为第 $i$ 步的加项贡献至多 $2^i3^w$，从 $i=0$ 起计。若 $4\cdot3^w\le2^h$，则末点不超过 $2^{h-1}$，并且这些末点在段内互异。否则由 $3^{147}<2^{233}$ 得 $w+2>147h/233$。

两个起点若有相同的长 $h$ 奇偶字，则末点之差等于起点之差乘 $3^w/2^h$，所以起点模 $2^h$ 同余。在 $[1,2^h]$ 每字至多一次。取 $z=12/7$ 和 $r=(1+z)z^{-147/233}$。全部字的权 $z^w$ 之和为 $(1+z)^h$，故后一类至多 $z^2r^h$ 个。由整数比较
$$
7^{86}12^{147}<19^{233},\qquad
19^{4660}<2^{4427}(7^{86}12^{147})^{20}
$$
可查 $1<r<2^{19/20}$。于是 $P_h\le P_{h-1}+h+z^2r^h$，累加得 $P_h\ll 2^{19h/20}$，常数与段无关。若全段都在 $H\ge1$ 以上，含等号，则
$$
\sum_u\frac1u\le \sum_{h\ge\lfloor\lg H\rfloor}2^{-h}P_{h+1}\le C H^{-1/20}
$$
对某绝对常数 $C$ 成立。对无限无重复高路，取有限前缀的上确界仍有此界。

**从无高圈到精确校正。** 在 $x\ge H$ 中只保留终点也在此范围的边，假定没有完全位于此范围的正周期。每条前向路在退出前无重复。记
$$
A_H(x)=x\prod_{u\to Tu}\frac{2Tu}{c(u)u},
$$
乘积沿从 $x$ 出发的全部保留边，退出那一步不计，无边时为 1。偶输入的因子为 1，奇输入的为 $1+1/(3u)$。由上界，乘积包括无限情形都收敛，且
$$
x\le A_H(x)\le x\exp(CH^{-1/20}/3),\qquad 2A_H(Tx)=c(x)A_H(x)
$$
后式限保留边。给定 $\varepsilon>0$，下文只取足够大的 $H$ 使指数因子严格小于 $1+\varepsilon$。

按能否沿保留边到达共同点分组，允许任一方走零步。这是等价关系，因同一条前向路的两个会合点中，较早的可继续走到较晚的。每组内任两点的 $A_H$ 值之比是有理数，沿两支边方程走到共同点即得，且分子分母只含素因子 2 和 3。每组选最小点 $s$，在开区间
$$
\left(A_H(s),(1+\varepsilon)e^{-CH^{-1/20}/3} A_H(s)\right)
$$
取有理数 $q$，令全组 $V(y)=q A_H(y)/A_H(s)$。于是各值有理、边方程保持、且落在所需范围。还可预先对每组任给整数 $K\ge0$，要求 $v_2(q)\ge K$，其中 $v_2$ 是非零有理数的分子与分母中 2 的指数之差。取充分大的 $m$，网格 $\{2^Kj/3^m:j\in\mathbb Z\}$ 必交该区间。可按最先可行的 $m$ 和最小合格分子选取。

**三项等价。** 若正周期点有共同上界，取 $H$ 超过它，上述构造证明一般有理校正存在。反之，固定 $\varepsilon=1$，取一个有校正的 $H$。完全留在高处的长 $p>0$ 圈若有 $w$ 个奇输入，绕圈相乘并消去正值会有 $2^p=3^w$，矛盾。每个正周期都经过 $1,\ldots,H-1$ 中的点，故全体正周期点属于至多 $H-1$ 个有限周期，合起来有界。

若还有全轨最终重复，取 $H$ 超过全体正周期点，则每条高路必退出。直接用 $A_H$ 即可，在退出前最后一点 $u$ 取值 $u$，沿保留边按 $V(x)=2V(Tx)/c(x)$ 反推。因 $c(x)$ 只有 1、3 两值，最简分母是 3 的非负整数次幂，当然也是奇数。两支相遇后反推使用同一段尾路，各点赋值一致。

最后，若有奇分母校正，每个高点的 $v_2(V(x))$ 是非负整数，沿每条保留边精确减一。没有无限高路。任何正轨道若无重复，在有限集 $[1,H-1]$ 中只能停留有限次，截去开头后将成为无限高路，矛盾。正周期点有界已由一般校正推出。三种要求皆已双向证明，未判定其本身的真值。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let c : ℕ → ℚ := fun x => if x % 2 = 0 then 1 else 3; let F : Prop := ∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → Tn p x = x → x ≤ M; let R : Prop := ∀ x : ℕ, 0 < x → ∃ i j : ℕ, i < j ∧ Tn i x = Tn j x; let B : (ℕ → ℚ → Prop) → Prop := fun P => ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ ∀ H : ℕ, N ≤ H → ∃ V : ℕ → ℚ, ∀ x : ℕ, H ≤ x → (x : ℝ) ≤ (V x : ℝ) ∧ (V x : ℝ) ≤ (1 + ε) * (x : ℝ) ∧ P x (V x) ∧ (H ≤ T x → 2 * V (T x) = c x * V x); (F ↔ B (fun _ _ => True)) ∧ ((F ∧ R) ↔ B (fun _ q => Odd q.den)) ∧ ((F ∧ R) ↔ B (fun _ q => ∃ m : ℕ, q.den = 3 ^ m)))
~~~

</details>

## scale-merge-budget

**高路会合的时间差与分母的 2 幂因子**　等价定理　[L-collatz-scale-merge-budget](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-scale-merge-budget)

正整数上，偶数 x 取 T(x)=x/2、c(x)=1，奇数 x 取 T(x)=(3x+1)/2、c(x)=3。固定正整数 a,b。证明以下两项等价。第一，对每个实数 ε&gt;0 及所有充分大的正整数 H，要求存在定义在整数 x≥H 上的有理值函数 V，满足 x≤V(x)≤(1+ε)x，且只要 T(x)≥H 就有 2V(T(x))=c(x)V(x)。另要求每个 V(y) 的最简正分母中的最大 2 幂因子 d(y) 满足 d(y)ᵇ≤(y+1)ᵃ。第二，对所有充分大的正整数 H，每个整数 x≥H 各有正整数 C。只要从 x 和 y≥H 分别走 i 和 j 步到同一点，两段含首尾均不低于 H，就有 2^(ib)≤C·2^(jb)·(y+1)ᵃ。步数是非负整数，允许提前相遇，C 可依赖 H,x。

<details><summary>English statement and starting points</summary>

For positive integers x put (Tx,c(x))=(x/2,1) for even x and ((3x+1)/2,3) for odd x. Fix integers a,b&gt;0. Show these are equivalent. First, for every real ε&gt;0 and all sufficiently large integers H≥1 require V on integers x≥H with rational values x≤V(x)≤(1+ε)x and 2V(Tx)=c(x)V(x) whenever Tx≥H. Also require d(y)^b≤(y+1)^a, where d(y) is the largest power of 2 dividing the reduced denominator of V(y). Second, for all large integers H≥1 each integer x≥H admits an integer C&gt;0 with 2^(ib)≤C·2^(jb)·(y+1)^a whenever x and y meet after i and j steps respectively, both paths ≥H including endpoints. Allow zero steps and prior meetings.

Each retained edge decreases the 2-adic valuation of a nonzero rational value by one. Compute it along both branches, then check the sign for a zero-step second path. For the converse, one choice at a representative must work on every incoming branch. First eliminate the odd additive term over the reals, then use the available slack to choose a rational starting value. It must have both the right size and a sufficiently large valuation. Prove both implications, covering repeated meetings and distant incoming branches. The criterion would rule out high cycles, but the reduction does not supply the required constants for the dynamics.

</details>

**如何着手**　每条保留边都会使非零有理值的 2 进赋值下降一。先在会合处写两次这个赋值，并用第二支走零步的情形核对不等号方向。反向要让同一个初值适用于会合分量内所有点，可先在实数中消掉奇步加项，再在余量内挑选有理初值。这个初值既要满足实数大小限制，又要有足够高的 2 进赋值，两个条件需要同时兑现。请证明这两个条件相互推出，尤其要处理重复会合和从远处汇入的支路。判据成立会排除高圈，但这道归约不提供每个起点所需的常数。

**纸面推导**

设 $v(q)=v_2(q)$ 为非零有理数的分子中 2 的指数减去分母中 2 的指数，记 $t(y)=\max(0,-v(V(y)))$，则 $d(y)=2^{t(y)}$。给定校正，取 $\varepsilon=1$ 对应的每个充分大 $H$。保留边上 $v$ 每步下降一，所以会合时
$$
v(V(x))-i=v(V(y))-j,\qquad i-j\le \max(0,v(V(x)))+t(y).
$$
于是取 $C=2^{b\max(0,v(V(x)))}$ 即得所求。若 $j=0$，结论正是对高路后续各点 $y=T^ix$ 的大小下界。

反之取满足会合条件的 $H$。若存在完全高于或等于 $H$ 的圈，取圈上 $x=y$，$j=0$，$i$ 遍历周期的正倍数，因 $b>0$ 不等式无法成立。所以从任一高点沿两端均高的边行走，不会发生重复。

为使构造独立，给出够用的倒数尾估计。在有限无重复段，记 $P_h$ 为不超过 $2^h$ 的点数。$P_0\le1$，当 $h\ge1$ 时，去掉余步不足 $h$ 的至多 $h$ 项。对所余被计点 $u$，设前 $h$ 个输入含 $w$ 个奇数。展开仿射式得 $2^hT^hu\le3^w(u+2^h-1)$，故当 $4\cdot3^w\le2^h$ 时，这些互异的后继末点都计入 $P_{h-1}$。其余满足 $w+2>3h/5$，因为 $3^3<2^5$。同一奇偶字下两末点之差是两起点之差乘 $3^w/2^h$，故 $[1,2^h]$ 内每字至多一次。以 $z=3/2$ 加权，所有长 $h$ 字的总权 $\sum z^w=(1+z)^h$，给出
$$
P_h\le P_{h-1}+h+z^2r^h,\qquad r=(1+z)z^{-3/5},\qquad 1<r^5=3125/108<2^5.
$$
累加得 $P_h\ll r^h$。从而高路上
$$
\sum_u u^{-1}\le \sum_{h\ge\lfloor\log_2 H\rfloor}2^{-h}P_{h+1}\le L(H),\qquad L(H)\longrightarrow0.
$$
这里 $L(H)$ 可取固定常数乘 $(r/2)^{\lfloor\log_2 H\rfloor}$，对无限路先用任意有限前缀，再取上确界。

令 $A(y)$ 为 $y$ 乘以从 $y$ 起所有保留边的因子 $2Tu/(c(u)u)$ 之积。各因子为 1 或 $1+1/(3u)$，所以乘积收敛，
$$
y\le A(y)\le y e^{L(H)/3},\qquad 2A(Tu)=c(u)A(u)
$$
后式只在保留边上使用。给定 $\varepsilon>0$，再取 $H$ 足够大使 $e^{L(H)/3}<1+\varepsilon$。按高路有公共点分组。这是等价关系，因为沿中间一条路的两个公共点能顺推至较晚的那个。同组 $A$ 值之比有理，沿两路到共同点消去其值即可。

每组选最小点 $x$，取会合条件所给的 $C$，选整数 $K\ge0$ 使 $2^{bK}\ge C$。在
$$
A(x)<q<(1+\varepsilon)e^{-L(H)/3}A(x)
$$
内选 $q=2^K m/3^\ell$，正整数 $m,\ell$ 可行，因为网格间距趋于零。令该组 $V(y)=q A(y)/A(x)$。此时每点都在所需大小范围内，边方程和有理性均已满足。对任何高路会合 $T^ix=T^jy$，
$$
2^{-b v(V(y))}=2^{b(i-j-v(q))}\le C\,2^{-bK}(y+1)^a\le(y+1)^a.
$$
右端至少为 1，故左端与 1 取最大值得 $d(y)^b$ 后仍成立。同一个分量只用了一个 $C$ 和一个 $q$，无须对分量之间的初始赋值给出统一界。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let c : ℕ → ℚ := fun x => if x % 2 = 0 then 1 else 3; let B : (ℕ → ℚ → Prop) → Prop := fun P => ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ ∀ H : ℕ, N ≤ H → ∃ V : ℕ → ℚ, ∀ x : ℕ, H ≤ x → (x : ℝ) ≤ (V x : ℝ) ∧ (V x : ℝ) ≤ (1 + ε) * (x : ℝ) ∧ P x (V x) ∧ (H ≤ T x → 2 * V (T x) = c x * V x); let D : ℚ → ℕ → Prop := fun q t => (2 : ℕ) ^ t ∣ q.den ∧ ¬ ((2 : ℕ) ^ (t + 1) ∣ q.den); let G : ℕ → ℕ → ℕ → Prop := fun H x i => ∀ t : ℕ, t ≤ i → H ≤ Tn t x; ∀ a b : ℕ, 0 < a → 0 < b → (B (fun y q => ∃ t : ℕ, D q t ∧ ((2 : ℕ) ^ t) ^ b ≤ (y + 1) ^ a) ↔ (∃ N : ℕ, 0 < N ∧ ∀ H : ℕ, N ≤ H → ∀ x : ℕ, H ≤ x → ∃ C : ℕ, 0 < C ∧ ∀ y i j : ℕ, G H x i → G H y j → Tn i x = Tn j y → (2 : ℕ) ^ (i * b) ≤ C * 2 ^ (j * b) * (y + 1) ^ a)))
~~~

</details>

## scale-sparse-windows

**只在稀疏高度窗检查分母也能判定轨道重复和周期有界**　等价定理　[L-collatz-scale-sparse-windows](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-scale-sparse-windows)

正整数上，偶数 x 取 T(x)=x/2、c(x)=1，奇数 x 取 T(x)=(3x+1)/2、c(x)=3。记 L(y)=log₂(y+1)，α=log₂3。证明以下两项等价。其一，正周期点有共同上界，且每条正轨道均在两个不同时刻取相同值。其二，存在正整数 H 和定义在整数 x≥H 上的正有理值函数 V，只要 T(x)≥H 就有 2V(T(x))=c(x)V(x)。此外，对每个非负整数 K，存在整数 k≥K，使所有满足 α^k≤L(y)&lt;α^k+1 的整数 y≥H 都有 (k+1)(3/2)^t≤(y+1)3^k，其中 2^t 是 V(y) 最简正分母的最大 2 幂因子。各窗共用同一 H,V，不对 V 的大小另加限制。

<details><summary>English statement and starting points</summary>

For positive integers x put (Tx,c(x))=(x/2,1) for even x and ((3x+1)/2,3) for odd x. Write L(y)=log₂(y+1), α=log₂3. Prove that all positive periodic points are bounded and every positive orbit repeats a value if and only if some integer H≥1 admits a positive rational-valued V on integers x≥H with 2V(Tx)=c(x)V(x) whenever Tx≥H and the following property. For every integer K≥0 some integer k≥K gives (k+1)(3/2)^t≤(y+1)3^k for all integers y≥H with α^k≤L(y)&lt;α^k+1, where 2^t is the largest power of 2 dividing the reduced denominator of V(y). All windows use the same H,V. No size bound on V is imposed.

The exponent of 2 in the denominator eventually increases at every step of an infinite high path, but the heights may also grow. Start with T(x)+1=3(x+1)/2 on consecutive odd inputs. Estimate how many even inputs must precede a visit to a given window. At the crossing compare height and denominator growth separately. To construct a solution in the other direction, try assigning a value at the last high point. Prove both implications, including why a path without repetitions cannot skip all selected windows and why denominators away from the windows may be unrestricted. The equivalence does not establish existence of the rational solution.

</details>

**如何着手**　分母的 2 幂指数沿无限高路最终逐步增加，但高度也可能增长。可先对连续奇步用 T(x)+1=3(x+1)/2，再检查到达一个高度窗之前至少要有多少偶输入。对跨过窗口下界后的高度，应区分轨道值本身的增长与分母的增长，不能只数经过的步数。反向构造时可以在最后一个高点指定数值。请证明两个方向，特别说明为什么无重复路无法跳过所有选中的窗口，以及为何分母在别处不受限仍足够。等价归约只说明哪些检验能排除逃逸，不断言这样的有理解已经存在。

**纸面推导**

**由重复和有界构造解。** 取 $H$ 超过全体正周期点。每个高点的轨道最终进入一个圈，所以总会跌至 $H$ 以下。在退出前最后一点 $u$ 令 $V(u)=u$，对更早点按 $V(x)=2V(Tx)/c(x)$ 反推。每点到退出的剩余步数确定，赋值无冲突。最简分母只有素因子 3，故 $t=0$，由 $k+1\le3^k$ 知每窗都通过。

**固定一个有解的门槛。** 记 $v_2$ 为非零有理数的分子与分母中 2 的指数差。沿两端都高的边，$v_2(V)$ 每步下降一。因此高处无圈，每个正周期经过有限集 $[1,H-1]$，正周期点的并集有界。若正轨道没有重复，则只经过这个有限集有限次。从某项 $x$ 起，$x_n=T^n x$ 均在高处且互异，所以 $x_n\to\infty$。记 $v=v_2(V(x))$。在 $y=x_n$，
$$
t=\max(0,n-v)\ge n-v.
$$

**到窗前的偶步数。** 对连续 $r$ 个奇输入，段首设为 $u$，则 $T^ru+1=(3/2)^r(u+1)$。右边为整数，故 $2^r\mid u+1$，即 $r\le L(u)$。于是
$$
L(T^ru)=L(u)+(\alpha-1)r\le\alpha L(u).
$$
偶步使 $L$ 下降。若到达 $y=x_n$ 前有 $E$ 个偶输入，则所走的 $n$ 步至多包含 $E+1$ 块连续奇步。因此 $L(y)\le\alpha^{E+1} L(x)$。

对通过检验且足够大的 $k$，取首次 $L(x_n)\ge\alpha^k$ 的时刻。此时 $n>0$，因每步增长至多 $\alpha-1<1$，故 $L(x_n)<\alpha^k+1$。这里只用首次越过下界，任意落窗点无须是新纪录。固定整数 $m\ge1$ 使 $L(x)\le\alpha^{m-1}$，则 $E\ge k-m$。

**比较分母和高度。** 对偶输入 $u$ 有 $Tu+1=(u+1)(1+1/(u+1))/2$，故
$$
y+1=(x+1)(3/2)^n3^{-E}
\prod_{\substack{0\le i<n\\ x_i\ \mathrm{even}}}
\left(1+\frac1{x_i+1}\right).
$$
互异的偶输入从小到大第 $j$ 个至少为 $2j$。乘积取对数至多为 $\sum_{j=1}^E 1/(2j)\le(1+\ln(E+1))/2$。把这个上界和 $t\ge n-v$ 代回窗口条件，可得
$$
k+1\le (x+1)e^{1/2}(3/2)^v\,3^{k-E}\sqrt{E+1}.
$$
函数 $3^{-E}\sqrt{E+1}$ 在非负整数上递减，故对 $k\ge m$，右边至多为 $(x+1)e^{1/2}(3/2)^v3^m\sqrt{k+1}$。同一 $H,V,x$ 允许通过的 $k$ 任意大，矛盾。故每条正轨道都重复。

**增长率边界。** 写 $\beta=\log_2(3/2)$，$d(y)=2^t$。窗口内允许 $d(y)^\beta\le(y+1)3^k/(k+1)$。若某个正有理边解在所有高点满足 $d(y)^b\le(y+1)^a$，其中 $a,b>0$ 且 $b/a\ge\beta$，则 $d(y)^\beta\le y+1$，每窗都通过。这包括实数指数之比恰为 $\beta$ 的情形。对正整数 $a,b$ 等号不可能，因为它会给出 $2^{a+b}=3^a$。这里没有证明 $\beta$ 是最佳界。

若使用 scale-rational-correction 中已证的无重复段倒数和界，上述偶输入乘积还可直接界成与 $n$ 无关的常数。因 $E\ge k-m$，对同一条假定无重复的路，首次入窗时 $d(y)^\beta/((y+1)3^k)$ 有正的统一下界。因此将 $1/(k+1)$ 换成任一预先给定的正数列 $\delta_k\to0$，排除无限高路的方向仍成立。若还要保证反方向，对 $t=0$ 的构造可用窗内 $y+1\ge 2^{\alpha^k}$，一个充分条件是有任意大的 $k$ 满足 $\delta_k 3^k2^{\alpha^k}\ge1$。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let c : ℕ → ℚ := fun x => if x % 2 = 0 then 1 else 3; let F : Prop := ∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → Tn p x = x → x ≤ M; let R : Prop := ∀ x : ℕ, 0 < x → ∃ i j : ℕ, i < j ∧ Tn i x = Tn j x; let D : ℚ → ℕ → Prop := fun q t => (2 : ℕ) ^ t ∣ q.den ∧ ¬ ((2 : ℕ) ^ (t + 1) ∣ q.den); let L : ℕ → ℝ := fun y => Real.log ((y : ℝ) + 1) / Real.log 2; let α : ℝ := Real.log 3 / Real.log 2; ((F ∧ R) ↔ (∃ H : ℕ, 0 < H ∧ ∃ V : ℕ → ℚ, (∀ x : ℕ, H ≤ x → 0 < V x ∧ (H ≤ T x → 2 * V (T x) = c x * V x)) ∧ (∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∀ y : ℕ, H ≤ y → α ^ k ≤ L y → L y < α ^ k + 1 → ∃ t : ℕ, D (V y) t ∧ (k + 1) * (3 : ℕ) ^ t ≤ (y + 1) * 3 ^ k * 2 ^ t))))
~~~

</details>
