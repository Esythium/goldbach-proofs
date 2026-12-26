# 真实相遇、首达日期与连续起点窗口

[全辑索引](../README.md) · [相邻轨道的相遇日期与连续起点的奇步数](image.md)

本页列出数学题面和研究提示。折叠的 Lean 部分是需要证明的命题类型。条件定理只证明显式前提下的结论。

- [相邻起点在同一日期同奇步数首次抵达指定奇点](#image-paired-arrivals)　数学推导
- [相邻起点的错开相遇频率与可达周期](#image-lag-tail)　极限公式
- [由双路同步估计推出整段像对数的一次对数上界](#image-joint-contraction)　条件定理
- [带漏记与误报的相遇日期仍可恢复最小周期](#image-corrupted-lags)　数学推导
- [一次平移同时分离多个日期的不同像对](#image-offset-separation)　数学推导
- [从不同的首次到一日期判定同奇步数相遇的第一天](#image-first-hit-phase)　等价定理
- [两组真实前驱的相关和给出像对二阶矩的增量](#image-weighted-loss)　数学推导
- [从整段相遇失败数恢复等值段长度分布](#image-fusion-boundaries)　数学推导
- [奇步数极差首次越界的二阶矩和最大值界](#image-stopped-energy)　数学推导
- [固定起点低位后的极差增量和异常尺度总数](#image-residue-budget)　数学推导

全篇用快捷步 $T(2u)=u$、$T(2u+1)=3u+2$。令 $J_h(x)$ 数日期 $0,\dots,h-1$ 的奇输入，$P_h(x)=(T^hx,J_h(x))$。像对相同即为同日同奇步数的相遇。该关系随日期保持。只要求末点相同的情形另加说明。普通映射在奇数处只作三倍加一，因而 h 个快捷步等于 $h+J_h(x)$ 个普通步。

两个反复使用的事实都由逐步代入得到。若 $0≤h≤H$ 且 $u≥0$ 是整数，起点加 $u2^H$ 不改变前 h 个输入的奇偶，第 h 步终点正好增加 $u2^{H-h}3^{J_h(x)}$。每步之前两者相差偶数，依本步分支除二或乘三再除二。特别是 h 步奇重有周期 $2^h$。对于任意两个固定起点，它们的 $P_h$ 是否相同在同时加 $2^h$ 后也不变，尽管每个终点的数值本身并不周期。

以下给出普通数学证明或开放问题的边界。固定整数的实际轨道与完整二进周期内的平均分别计算，不能从一个尺度上的合流推断所有起点的长期归宿。

## image-paired-arrivals

**相邻起点在同一日期同奇步数首次抵达指定奇点**　数学推导　[L-collatz-image-paired-arrivals](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-image-paired-arrivals)

快捷映射 T 在偶数处减半，在奇数 x 处取 (3x+1)/2。给定正奇数 z 且 3∤z，正整数 r。记 Sₛ 为满足下列要求的正整数 x 的集合。4∣x，3^(4r+1)(x+1)≤z·2^(24r+8)，x 与 x+1 都在第 s 步首次抵达 z，且前 s 个输入各有 4r+1 个奇数。证明存在 3≤s≤24r+8 使 (24r+6)|Sₛ|≥C(4r,2r)C(2r,r)，其中 C 为二项式系数。允许 z 本身是周期点。

<details><summary>English statement and starting points</summary>

Let T halve even inputs and send odd x to (3x+1)/2. Fix a positive odd z not divisible by 3 and an integer r≥1. Let Sₛ contain the positive multiples x of 4 with 3^(4r+1)(x+1)≤z·2^(24r+8) for which x and x+1 first reach z at step s, each with exactly 4r+1 odd inputs in those s steps. Prove that some 3≤s≤24r+8 satisfies (24r+6)|Sₛ|≥C(4r,2r)C(2r,r), with C denoting binomial coefficients. The target itself may be periodic.

Odd predecessors obey 3w+1=2ᵉv. Find three distinct admissible exponents using residues modulo 9, then constrain the number of uses of each type. Treat the first backward step separately when the target lies on a cycle. Check whether first arrival on one date transfers from one odd source to two consecutive starts. This yields a multiplicity bound on a single time slice. An early visit on one schedule would not refute the result unless the required count fails at every permitted date.

</details>

**如何着手**　奇前驱 w 与目标 v 满足 3w+1=2ᵉv。可先按模 9 分别找出三种不同的合法 e，再限制每类的使用总数。周期目标要单独处理可能沿原圈倒走的第一步。最后检查同一天首次抵达是否能从一个奇源传给两个相邻起点。完成后可在固定日期比较相邻首达的实际重数。若反例只有某一个日程上的提前命中，还应排除其余合法日程，才能否定该规模的存在结论。

**纸面推导**

给定与 3 互素的正奇数 v，在 e=1 至 6 中恰有两个指数使 $2^ev$ 模 9 为 4 或 7。按 v 模 9 为 1、2、4、5、7、8，指数对依次为 (2,4)、(1,3)、(2,6)、(3,5)、(4,6)、(1,5)。小指数不超过 4，大指数不超过 6；小指数再加 6 得到第三个不超过 10 的指数。每个选择都给正奇数 $w=(2^ev-1)/3$ 且 $3∤w$。从 w 到下一奇数恰好走 e 个快捷步，落到 v。

从 z 倒走第一条奇前驱边，只看前两个选项，选出一个不在 z 正向轨道上的 w。确实，若有一个候选能从 z 抵达，则 z 已经在圈上，圈中只有一个奇数在取下一奇数后到 z，故最多排除一个选项。再反接 4r 条奇前驱边，三种选项分别用 2r、r、r 次。由于同一终点的三个前驱不同，而每个奇数的下一奇点唯一，固定深度的不同选择串一定给出不同的源 u，共有 $\binom{4r}{2r}\binom{2r}r$ 个。

从 u 到 z 的总步数 a 至多为 $6+4·2r+6r+10r=24r+6$，奇输入数为 4r+1。经过 w 以前不能命中 z，否则 z 能到 w。从 w 到 z 的中间点均为偶数。取 x=4u，左右两列分别是 $4u,2u,u,Tu$ 和 $4u+1,6u+2,3u+1,Tu$。它们在三步内都用了一个奇输入，故在 $s=a+2$ 同奇重到 z。由于 r≥1，从 Tu 仍能走到 w，所以右源不可能已在零步命中 z，其余新增中间点为偶数。首达成立。每个奇输入的快捷步至少保留三倍再除二，故 $3^{4r+1}(x+1)≤2^s z$，满足要求。最后 s 只有 24r+6 种可能，按 s 分组取最大组即得结论。

在固定 z 时，每个中央二项式至少是其所在行总和除以行长，所得人数至少为 $2^{6r}$ 除以 r 的多项式。相应高度尺度是常数乘 $(2^{24}/3^4)^r$，因 $2^{18}>2^{24}/3^4$，这条同步首达下界的幂指数严格超过 1/3。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let J : ℕ → ℕ → ℕ := fun h x => ((Finset.range h).filter (fun i => V i x % 2 = 1)).card; let F : ℕ → ℕ → ℕ → Prop := fun z s x => V s x = z ∧ ∀ j : ℕ, j < s → V j x ≠ z; let S : ℕ → ℕ → ℕ → Finset ℕ := fun z r s => (Finset.Icc 1 (z * 2 ^ (24 * r + 8))).filter (fun x => x % 4 = 0 ∧ 3 ^ (4 * r + 1) * (x + 1) ≤ z * 2 ^ (24 * r + 8) ∧ F z s x ∧ F z s (x + 1) ∧ J s x = 4 * r + 1 ∧ J s (x + 1) = 4 * r + 1); ∀ z r : ℕ, 0 < z → z % 2 = 1 → z % 3 ≠ 0 → 0 < r → ∃ s : ℕ, 3 ≤ s ∧ s ≤ 24 * r + 8 ∧ Nat.choose (4 * r) (2 * r) * Nat.choose (2 * r) r ≤ (24 * r + 6) * (S z r s).card)
~~~

</details>

## image-lag-tail

**相邻起点的错开相遇频率与可达周期**　极限公式　[L-collatz-image-lag-tail](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-image-lag-tail)

快捷映射 T 在偶数处减半，在奇数 x 处取 (3x+1)/2。固定正整数 N、D。对 1≤x≤N 和整数 d≥0，记 R(x,d) 为 T^(N+d)x=Tᴺ(x+1)。E(H) 计 0≤d&lt;H 内 R(x,d) 与 R(x,d+D) 恰一成立的格子 (x,d)，第二个日期可以越出观测窗。证明 H 趋于无穷时 E(H)/H 的极限等于按 x 求和的如下权重。若存在 d 使 R(x,d) 成立，右端又有最小正周期 p 且 p∤D，则权重为 2/p。其余情形权重为零。

<details><summary>English statement and starting points</summary>

Let T halve even inputs and send odd x to (3x+1)/2. Fix positive integers N and D. Write R(x,d) for T^(N+d)x=Tᴺ(x+1) when 1≤x≤N and d≥0. Let E(H) count the cells (x,d) with 0≤d&lt;H where exactly one of R(x,d) and R(x,d+D) holds. The latter date can lie outside the window. Prove that as H tends to infinity, E(H)/H converges to the sum of these weights over x. Assign 2/p if some R(x,d) holds and the right endpoint has least positive period p with p∤D. Assign zero in every other case.

Two visits to a fixed target give a positive return time. Separate rows with no hit, one hit or several hits. Check the finite prefix after translation by D and count complete periods. The limit detects reached cycles that remain sensitive to this lag. A proposed exception should distinguish periodicity of the target itself from later entry into a cycle. There is no uniform bound here on the first encounter, so the argument does not give the diagonal limit H=N.

</details>

**如何着手**　同一目标被击中两次，便有一个正返回时间。先按未击中、只中一次和多次击中分行，检查向左平移 D 后的有限前缀，再算整周期贡献。极限可识别哪些实际抵达的圈仍对给定时差敏感。若认为某行给出例外，应核实目标本身是否周期，单凭后来进入圈不足以赋予它正权重。此处没有对首次相遇日期的一致估计，不能直接令 H=N 同时放大。

**纸面推导**

固定 x，写 $v=T^N(x+1)$。无命中时整行贡献为零。只有一次命中时 v 不可能周期，平移前后至多有两个日期受影响。有两次命中时两日期之差是 v 的正返回时间。令 p 为 v 的最小正返回时间，a 为此行第一次命中的日期。对任意 $d≥a$，将 $d-a$ 除以 p，余数 r 满足 $T^{N+d}x=T^rv$。由最小性，这等于 v 当且仅当 r 为零。

故从 a 起，两个命题分别测试模 p 的剩余类 a 和 $a-D$。若 $p∣D$，它们总是相同。其余情况两类不交，每 p 个日期中恰有两处不同。在任意 H 个日期组成的初段，从 a 起的部分剔除完整周期后余下不足 p 项，a 之前至多 a 项。固定 x 后这些误差除以 H 趋于零。最后只对固定的 N 行相加。特别地，右端虽最终入圈但自身不周期时，重复访问不可能，权重仍为零。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; ∀ N D : ℕ, 0 < N → 0 < D → (let R : ℕ → ℕ → Prop := fun x d => V (N + d) x = V N (x + 1); let A : ℕ → ℕ → Prop := fun x p => 0 < p ∧ V p (V N (x + 1)) = V N (x + 1); let w : ℕ → ℝ := fun x => if e : ∃ p : ℕ, A x p then (if (∃ d : ℕ, R x d) ∧ ¬ (Nat.find e ∣ D) then (2 : ℝ) / (Nat.find e : ℝ) else 0) else 0; let E : ℕ → ℕ := fun H => ∑ x ∈ Finset.Icc 1 N, ((Finset.range H).filter (fun d => ¬ (R x d ↔ R x (d + D)))).card; Filter.Tendsto (fun H : ℕ => (E H : ℝ) / H) Filter.atTop (nhds (∑ x ∈ Finset.Icc 1 N, w x))))
~~~

</details>

## image-joint-contraction

**由双路同步估计推出整段像对数的一次对数上界**　条件定理　[L-collatz-image-joint-contraction](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-image-joint-contraction)

快捷映射 T 在偶数处减半，在奇数 x 处取 (3x+1)/2。令 Jₕ(x) 数前 h 个输入的奇数个数，Pₕ(x)=(Tʰx,Jₕ(x))。令 Q(a,u)=(Tˡz,u+Jₗ(z))，其中 z=a+3ᵘy。假设有 C&gt;0，对所有满足 u≤v、l≥1 的非负整数 a,b,u,v,l，均匀取 0≤y&lt;2ˡ 时，Q(a,u) 与 Q(b,v) 不等的概率至多 C(1+s+√|b/3ˢ−a|)/√l，s=v−u。证明存在 A,B&gt;0 对整数 D≥2、h≥0 有下列结论。均匀取 0≤x&lt;2ʰ，令 n 为 Pₕ 在 x 至 x+D−1 上的不同取值数。则 √h·Pr(n&gt;1)≤B(1+ln D)，且 h≥A(1+ln D) 时 √h·E(n−1)≤B(1+ln D)。

<details><summary>English statement and starting points</summary>

Let T halve even inputs and send odd x to (3x+1)/2. Write Jₕ(x) for the number of odd inputs among the first h steps, and Pₕ(x)=(Tʰx,Jₕ(x)). Define Q(a,u)=(Tˡz,u+Jₗ(z)) for z=a+3ᵘy. Assume a constant C&gt;0 works for all nonnegative integers a,b,u,v with u≤v and all integers l≥1. With y uniform on 0≤y&lt;2ˡ and s=v−u, the probability that Q(a,u) differs from Q(b,v) is at most C(1+s+√|b/3ˢ−a|)/√l. Prove that there are A,B&gt;0 such that for all integers D≥2 and h≥0, with x uniform on 0≤x&lt;2ʰ and n the number of distinct values of Pₕ on x through x+D−1, we have √h·Pr(n&gt;1)≤B(1+ln D). If h≥A(1+ln D), also prove √h·E(n−1)≤B(1+ln D).

After fixing the low t bits, each state is affine in the remaining integer with odd slope. Sort distinct pairs by odd count and compare adjacent representatives. Track their number together with the sum of square roots of affine intercepts to avoid paying for all D initial paths repeatedly. Separate the short-time probability bound from the long-time expectation bound. Failure of the two-path estimate alone would challenge the premise. Full-period averages still do not control a prescribed start.

</details>

**如何着手**　给定起点低 t 位，每条路径的当前状态都是未来整数的奇斜率仿射式。先按累计奇步数排列不同像对，比较相邻代表。试着同时跟踪代表数和仿射截距平方根之和，防止每次都按最初的 D 条路径付费。证明须把较短日期的概率和较长日期的期望分开。若双路估计失效，仅说明假设需调整。即使结论成立，完整周期的平均仍不能代替对指定起点的控制。

**纸面推导**

固定 D。所有平均都可在有限集合上计算。日期 t 看到低 t 位 $x<2^t$，再读 l 位即以 $x+2^ty$ 代替 x，$0≤y<2^l$ 均匀。对 $0≤i<D$ 写 $u_i=J_t(x+i),a_i=T^t(x+i)$，定义实截距 $E_i=a_i-3^{u_i}x/2^t$。初值是 i，读下一位后按该路下一步的输入奇偶 $e=0,1$ 更新成 $(3^e E_i+e)/2$。这是因为加入高位不改前 t 个奇偶，原来的末点增加 $3^{u_i}y$ 而截距不变。故截距均非负。

按 $(u_i,E_i)$ 去重与按像对去重相同。每类任选一名当前代表，记人数 $n_t$，记 $W_t=\sum\sqrt{E_i}$ 只加这些代表。已合并者在所有延长中均保持相同。按 $u_i$ 非降排代表，比较每一邻对。若参数为 $(a,u),(b,v)$，则
$$|b/3^{v-u}-a|=|E_{\rm right}/3^{v-u}-E_{\rm left}|\le E_{\rm right}+E_{\rm left}.$$
未来的不同像对数减一至多是这张表中相邻而将来仍不等的对数。用题设，每份截距的平方根收取至多两次，所有相邻奇重差相加至多 t。因此给定当前低位的平均满足
$$\mathbb E_x(n_{t+l}-1)\le C'(t+n_t+W_t)/\sqrt l.$$

对每份当前代表，下一位分别给两种奇偶，因为斜率为奇数。故其更新后的截距平方根均值至多 $\lambda\sqrt{E_i}+1$，其中 $\lambda=(1+\sqrt3)/(2\sqrt2)<1$。逐位条件平均 l 次，保留重复者至末日再去重只会减小非负和，得
$$\mathbb E_x W_{t+l}\le \lambda^l W_t+c n_t,\qquad c=(1-\lambda)^{-1}.$$
这里没有条件于某份代表未来是否仍被保留。

取 $0<\epsilon\le1$ 使 $\epsilon c\le1/4$，固定整数 $b≥1$ 使 $\lambda^b\le1/4$ 且 $C'/\sqrt b\le\epsilon/4$。令 $U_t=n_t+\epsilon W_t$。两式加权得 $\mathbb E_x U_{t+b}\le1+C't/\sqrt b+U_t/2$。初值不超过 $2D^{3/2}$，取全平均逐块迭代 k 次，几何和给出 $\mathbb E U_{kb}\le 2(1+C'kb/\sqrt b)+2^{1-k}D^{3/2}$。令 $t_0=b\lceil2\log_2 D\rceil$，于是 $\mathbb E U_{t_0}=O(1+\ln D)$。在 $h≥2t_0$ 时从 $t_0$ 再用第一式，$l=h-t_0≥h/2$，即得期望界。因 $n_h≥1$，概率界随之成立。在更早的日期直接用概率不超过一以及 $\sqrt{2t_0}=O(1+\ln D)$。调整 A、B 即可。

双路估计的背景见 [David Leen 的文稿](https://doi.org/10.5281/zenodo.23268755)，多路上界可与 [Weaver 第 124 号文稿](https://rstation.ai/problems/collatz/papers/124/v1) 对照。此处推导依赖题面中对所有参数同时有效的双路假设。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let J : ℕ → ℕ → ℕ := fun h x => ((Finset.range h).filter (fun i => V i x % 2 = 1)).card; let P : ℕ → ℕ → ℕ × ℕ := fun h x => (V h x, J h x); let Q : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ := fun l a u y => (V l (a + 3 ^ u * y), u + J l (a + 3 ^ u * y)); let F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := fun l a b u v => ((Finset.range (2 ^ l)).filter (fun y => Q l a u y ≠ Q l b v y)).card; let n : ℕ → ℕ → ℕ → ℕ := fun h D x => ((Finset.range D).image (fun i => P h (x + i))).card; (∃ C : ℝ, 0 < C ∧ ∀ l a b u v : ℕ, 0 < l → u ≤ v → (F l a b u v : ℝ) * Real.sqrt l ≤ C * 2 ^ l * (1 + ((v - u : ℕ) : ℝ) + Real.sqrt |(b : ℝ) / 3 ^ (v - u) - a|)) → (∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ h D : ℕ, 2 ≤ D → (((((Finset.range (2 ^ h)).filter (fun x => 1 < n h D x)).card : ℝ) * Real.sqrt h ≤ B * 2 ^ h * (1 + Real.log D)) ∧ (A * (1 + Real.log D) ≤ h → (∑ x ∈ Finset.range (2 ^ h), ((n h D x : ℝ) - 1)) * Real.sqrt h ≤ B * 2 ^ h * (1 + Real.log D)))))
~~~

</details>

## image-corrupted-lags

**带漏记与误报的相遇日期仍可恢复最小周期**　数学推导　[L-collatz-image-corrupted-lags](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-image-corrupted-lags)

快捷映射 T 在偶数处减半，在奇数 x 处取 (3x+1)/2。取非负整数 t,x,y,H,b。令 L 为 0≤d&lt;H 中使 T^(t+d)x=Tᵗy 的全部整数日期，S 为同一窗口内记录的日期集合。设 S 中至多 b 项不在 L，且 |L|&gt;1+2|L∖S|+2b。记 c(j) 为 d 和 d+j 均在 S 的整数 d 的数目。证明 Tᵗy 有最小正周期 p，c(p)&gt;2b，且任何满足 c(j)&gt;2b 的正整数 j 都能被 p 整除。因此最小的此类 j 恰为 p。

<details><summary>English statement and starting points</summary>

Let T halve even inputs and send odd x to (3x+1)/2. Fix nonnegative integers t,x,y,H,b. Let L be all dates 0≤d&lt;H with T^(t+d)x=Tᵗy, and let S be a set of recorded dates in that window. Assume at most b members of S lie outside L and |L|&gt;1+2|L∖S|+2b. Let c(j) count integers d such that both d and d+j belong to S. Prove that Tᵗy has a least positive period p with c(p)&gt;2b, and p divides every positive integer j with c(j)&gt;2b. Thus the least such j is exactly p.

Repeated visits to one target form an unbroken arithmetic progression of true dates. Count how many neighboring pairs one deletion can destroy, then fix a test lag and count how many spurious pairs one false report can create. Charge the two losses separately. This recovers a period from a noisy date table. Failure of the procedure below the stipulated number of hits does not imply that the target is off a cycle.

</details>

**如何着手**　同一目标被反复击中时，真实日期构成一段无缺口的等差数列。可以先算删掉一项至多破坏多少相邻对，再固定待测时差，控制每个误报日期能制造多少假对。两边的损失应分别核算。该判据允许直接从有噪声的日期表提取周期。若某个样本没有达到假设中的命中数，恢复失败只能说明这组数据不足，不能据此断定目标不在圈上。

**纸面推导**

条件保证 L 至少有两项，故目标有正返回时间。以 p 表示最小正返回时间。从首次击中起把经过的时间除以 p，余数仍是目标的返回时间时只能为零。因此 L 是一段公差为 p 的完整等差表，有 $|L|-1$ 对相邻项。每个漏记项至多破坏其中两对，故 $c(p)≥|L|-1-2|L∖S|>2b$。对于给定 $j>0$，每个误报项至多充当一次左端和一次右端，若 $c(j)>2b$ 就有一对两端都真，差 j 必是 p 的倍数。

严格不等号有作用。取 $t=0,x=y=1,H=5$，则 $L=\{0,2,4\}$。无误报，漏掉 2 后保留 0 和 4，恰有 $|L|=1+2|L∖S|$，最小可见时差变成 4。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; ∀ t x y H b : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.range H → (let L := (Finset.range H).filter (fun d => V (t + d) x = V t y); let c : ℕ → ℕ := fun j => (S.filter (fun d => d + j ∈ S)).card; (S \ L).card ≤ b → 1 + 2 * (L \ S).card + 2 * b < L.card → ∃ p : ℕ, 0 < p ∧ V p (V t y) = V t y ∧ (∀ j : ℕ, 0 < j → j < p → V j (V t y) ≠ V t y) ∧ 2 * b < c p ∧ (∀ j : ℕ, 0 < j → 2 * b < c j → p ∣ j)))
~~~

</details>

## image-offset-separation

**一次平移同时分离多个日期的不同像对**　数学推导　[L-collatz-image-offset-separation](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-image-offset-separation)

快捷映射 T 在偶数处减半，在奇数 x 处取 (3x+1)/2。令 Jₕ(x) 数前 h 个输入的奇数个数，Pₕ(x)=(Tʰx,Jₕ(x))。任取非负整数的有限集 S 与非负整数 H。对非负整数 u，把 S 中所有起点同时加 u·2ᴴ，并取从第 0 步至第 H 步出现过的所有末点，同一数值只计一次。证明除至多 |S|²(H+1)² 个 u 外，该总数恰为从 h=0 到 H 的 |Pₕ(S)| 之和，其中右边用平移前的起点。日期不同的相遇也在计数范围内。

<details><summary>English statement and starting points</summary>

Let T halve even inputs and send odd x to (3x+1)/2. Write Jₕ(x) for the number of odd inputs among the first h steps, and Pₕ(x)=(Tʰx,Jₕ(x)). Fix a finite set S of nonnegative integers and an integer H≥0. For a nonnegative integer u, add u·2ᴴ to every start in S. Count the distinct values seen at any of the dates 0 through H, counting a value only once even across dates. Prove that for all but at most |S|²(H+1)² choices of u this total equals the sum of |Pₕ(S)| over h=0 through H, evaluated before translation.

The translation preserves the first H parities. Compute the slope of each endpoint in the translation parameter. Test whether different dates can give identical affine functions before counting integral intersections of different slopes. One exceptional set must work simultaneously for all dates. An extra collision at one translation is allowed. This transfers counts on several time slices to the union of actual orbit values, without a lower bound at the original location.

</details>

**如何着手**　平移保留了前 H 步的奇偶。逐步求出每个末点关于平移参数的斜率，先检查不同日期是否可能有完全相同的仿射式，再处理斜率相异时的整数交点。证明应提供一个对全部日期同时有效的例外集。单一日期或单个平移上的额外碰撞不构成反例。这能把多个时间片的像对计数转成一批真实整数轨道上的联合取值数，但没有固定原点处的下界。

**纸面推导**

对 $x∈S,0≤h≤H$，平移后的末点为
$$f_{x,h}(u)=T^hx+2^{H-h}3^{J_h(x)}u.$$
逐步归纳即可，因为每个未走完的日期之前，平移产生的差是偶数。斜率中 2 的指数唯一决定 h，随后 3 的指数决定奇重。故两式恒等当且仅当日期相同且原像对相同。其余情形，斜率相同则无交点，斜率不同则非负整数交点为空或仅一个。这也给出任取两条原始记录时，相遇参数集为空、单点或全部的分类。

先合并恒等式，剩下 m 条互异直线，其中 $m=\sum_{h=0}^H|P_h(S)|$。取每一对的全部非负整数交点组成 B，则 $|B|≤\binom m2≤|S|^2(H+1)^2$。在 B 外 m 个值全部不同。事实上，在某个 u 聚成大小为 q 的组时，亏损 $q-1$ 至多是该组消耗的交点对数 $\binom q2$，因此所有 u 上的亏损之和也至多 $\binom m2$。S 为空时取 B 为空。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let J : ℕ → ℕ → ℕ := fun h x => ((Finset.range h).filter (fun i => V i x % 2 = 1)).card; let P : ℕ → ℕ → ℕ × ℕ := fun h x => (V h x, J h x); ∀ S : Finset ℕ, ∀ H : ℕ, ∃ B : Finset ℕ, B.card ≤ S.card ^ 2 * (H + 1) ^ 2 ∧ ∀ u : ℕ, u ∉ B → (((S ×ˢ Finset.range (H + 1)).image (fun a => V a.2 (a.1 + u * 2 ^ H))).card = ∑ h ∈ Finset.range (H + 1), (S.image (P h)).card))
~~~

</details>

## image-first-hit-phase

**从不同的首次到一日期判定同奇步数相遇的第一天**　等价定理　[L-collatz-image-first-hit-phase](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-image-first-hit-phase)

快捷映射 T 在偶数处减半，在奇数 x 处取 (3x+1)/2。令 Jₕ(x) 数前 h 个输入的奇数个数，Pₕ(x)=(Tʰx,Jₕ(x))。设正整数 x、y 都能到 1，从零步开始计时，首次到 1 的快捷日期分别为 a、b，且 a&lt;b。证明对每个非负整数 h，Pₕ(x)=Pₕ(y) 当且仅当 b≤h+1 且 a+2J\_b(y)=b+2J\_a(x)。也就是说，若后一个等式成立则第一次同日同奇重相遇恰在 b−1，否则永远不会发生这种相遇。允许 x=1。

<details><summary>English statement and starting points</summary>

Let T halve even inputs and send odd x to (3x+1)/2. Write Jₕ(x) for the number of odd inputs among the first h steps, and Pₕ(x)=(Tʰx,Jₕ(x)). Suppose positive integers x and y both reach 1, with respective first hitting dates a&lt;b, counting from date zero. Prove for every nonnegative integer h that Pₕ(x)=Pₕ(y) if and only if b≤h+1 and a+2J\_b(y)=b+2J\_a(x). Thus if the latter equality holds, the first encounter with equal odd counts is exactly at b−1. Otherwise no such encounter occurs. The case x=1 is allowed.

Once two pairs agree they stay equal. Examine the day before the later first visit to 1, then count odd inputs along the cycle through 1 and 2. For necessity, rule out an encounter before the earlier first visit as well. The test identifies examples where a common pair is compatible with unequal ordinary first hitting times. Without verified first visits for both starts, finite prefixes alone do not yield this classification.

</details>

**如何着手**　两条轨道一旦像对相同，以后每一天仍相同。先分析较晚者首次到 1 的前一天，再向后按 1 与 2 的循环核对奇输入数。证明必要性时要排除在较早者首次到 1 之前已经相遇的可能。这个判据能识别合流后普通首达时间仍有差异的样本；若假设中的两次首达未经证实，仅有有限轨道前缀就不能对其长期是否相遇作出同样判断。

**纸面推导**

若在 $h<a$ 相遇，则在 a 也相遇，违背 $b>a$。若 $a≤h<b-1$，左侧已经在 1 与 2 上交替，右侧到 1 至少还需两步，故不可能相遇。这给出 $b≤h+1$。

在 $h≥b-1$ 时，若相遇，取一个不早于 h、形如 $b+2m$ 的日期。在该日两边都等于 1，故 $b-a$ 为偶数。左侧累计奇输入为 $J_a(x)+(b-a)/2+m$，右侧为 $J_b(y)+m$，整理即得所需等式。

反过来，等式给出 $b-a=2r$ 且 $J_b(y)=J_a(x)+r$，其中 $r≥1$。正整数中 1 的唯一快捷前驱为 2，所以右侧在 $b-1$ 为 2，奇输入数仍为 $J_b(y)$。左侧自 a 起又走 $2r-1$ 步，也到 2，恰多 r 个奇输入。像对从这天起相同。

普通步在奇输入处多走一步，附加的中间值 $3z+1≥4$ 不会提前击中 1。故这时普通首达日期相差 $(b+J_b(y))-(a+J_a(x))=3r$。例如 4 和 5 的快捷首达日为 2、4，像对从第 3 天起相等，普通首达日却是 2、5。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let J : ℕ → ℕ → ℕ := fun h x => ((Finset.range h).filter (fun i => V i x % 2 = 1)).card; let P : ℕ → ℕ → ℕ × ℕ := fun h x => (V h x, J h x); let F : ℕ → ℕ → Prop := fun x a => V a x = 1 ∧ ∀ j : ℕ, j < a → V j x ≠ 1; ∀ x y a b h : ℕ, 0 < x → 0 < y → F x a → F y b → a < b → (P h x = P h y ↔ b ≤ h + 1 ∧ a + 2 * J b y = b + 2 * J a x))
~~~

</details>

## image-weighted-loss

**两组真实前驱的相关和给出像对二阶矩的增量**　数学推导　[L-collatz-image-weighted-loss](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-image-weighted-loss)

快捷映射 T 在偶数处减半，在奇数 x 处取 (3x+1)/2。令 Jₕ(x) 数前 h 个输入的奇数个数，Pₕ(x)=(Tʰx,Jₕ(x))。给定非负整数的有限集 S 与任意实值权函数 w。记 Aⱼ=Pⱼ(S)，mⱼ(q) 是 S 中 Pⱼ(x)=q 的 x 的权和，空组权和为零。令 Eⱼ 为 Aⱼ 各组权和的平方之和。证明每个 j≥0 都有 Eⱼ₊₁−Eⱼ=2∑mⱼ(v,k)mⱼ(3v+1,k+1)，其中遍历 Aⱼ 内 v 为奇数的所有 (v,k)。允许负权。

<details><summary>English statement and starting points</summary>

Let T halve even inputs and send odd x to (3x+1)/2. Write Jₕ(x) for the number of odd inputs among the first h steps, and Pₕ(x)=(Tʰx,Jₕ(x)). Let S be a finite set of nonnegative integers and w any real weight function. Write Aⱼ=Pⱼ(S) and let mⱼ(q) be the weight sum over x in S with Pⱼ(x)=q, zero for an empty group. Let Eⱼ be the sum of squared group weights over Aⱼ. Prove for every j≥0 that Eⱼ₊₁−Eⱼ=2∑mⱼ(v,k)mⱼ(3v+1,k+1), summed over (v,k) in Aⱼ with v odd. Negative weights are allowed.

Each pair determines the pair one day later. Group by the new value, test whether two different predecessors of the same parity can contribute and then find the odd-count offset across opposite parities. This assigns new encounters to specific branches for correlation estimates. Test the sign by giving opposite weights to two paths that merge. A decrease in the second moment is compatible with the identity, so monotonicity from nonnegative weights cannot be assumed.

</details>

**如何着手**　每个像对唯一决定下一日的像对。可以按下一日的取值倒查，先判断具有相同奇偶性的两个不同前驱能否贡献，再确定异奇偶前驱间的奇重偏差。这样能把所有首次同重相遇分配到具体的奇偶分支，供相关和估计使用。检查符号时可把合流的两行赋以相反权重，二阶矩下降并不违背题设等式，故不能将非负权下的单调性照搬过来。

**纸面推导**

每个旧组 $(v,k)$ 整体送到 $(Tv,k+v\bmod2)$，不同旧组若有相同新组，则末点 v 的奇偶相反，否则同一支的单射性及奇重增量相同会迫使旧组相同。设奇侧为 $(v,k)$，偶侧为 $(w,l)$，则 $(3v+1)/2=w/2$ 且 $k+1=l$。反之 $w=3v+1,l=k+1$ 时确实合流。每个新组至多有两个旧组，若有两个便由唯一奇侧索引。仅一个旧组时平方项不变，有两个时增加量为两组权和之积的两倍。求和并以缺组为零便得公式。

这也判定一对起点首次同日同重相遇的方向。取 $j=h-1$，轮流指定哪一侧末点为奇，检验上面两式即可。旧组不同保证此前从未相遇，因为一旦相同就保持。以 $S=\{4,5\}$，权为 $1,-1$ 为例，第 2 日像对是 $(1,0),(4,1)$，第 3 日皆为 $(2,1)$，故 E 从 2 降到 0。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let J : ℕ → ℕ → ℕ := fun h x => ((Finset.range h).filter (fun i => V i x % 2 = 1)).card; let P : ℕ → ℕ → ℕ × ℕ := fun h x => (V h x, J h x); ∀ S : Finset ℕ, ∀ w : ℕ → ℝ, (let A : ℕ → Finset (ℕ × ℕ) := fun j => S.image (P j); let m : ℕ → ℕ × ℕ → ℝ := fun j q => ∑ x ∈ S.filter (fun x => P j x = q), w x; let E : ℕ → ℝ := fun j => ∑ q ∈ A j, (m j q) ^ 2; ∀ j : ℕ, E (j + 1) - E j = 2 * ∑ q ∈ (A j).filter (fun q => q.1 % 2 = 1), m j q * m j (3 * q.1 + 1, q.2 + 1)))
~~~

</details>

## image-fusion-boundaries

**从整段相遇失败数恢复等值段长度分布**　数学推导　[L-collatz-image-fusion-boundaries](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-image-fusion-boundaries)

快捷映射 T 在偶数处减半，在奇数 x 处取 (3x+1)/2。令 Jₕ(x) 数前 h 个输入的奇数个数，Pₕ(x)=(Tʰx,Jₕ(x))。任取非负整数 h。令 B(k) 数 0≤x&lt;2ʰ 中 Pₕ 在从 x 起连续 k 个整数上不恒定的 x。若 Pₕ(x)≠Pₕ(x+1)，称 x 为边界。对每个正整数 D，令 L(D) 数 0≤x&lt;2ʰ 中 x 和 x+D 同为边界且严格介于它们之间没有边界的 x。所有窗口都用实际整数延伸。证明 2B(D+1)=B(D)+B(D+2)+L(D)。

<details><summary>English statement and starting points</summary>

Let T halve even inputs and send odd x to (3x+1)/2. Write Jₕ(x) for the number of odd inputs among the first h steps, and Pₕ(x)=(Tʰx,Jₕ(x)). Fix an integer h≥0. Let B(k) count the starts 0≤x&lt;2ʰ for which Pₕ is nonconstant on k consecutive integers starting at x. Call x a boundary if Pₕ(x)≠Pₕ(x+1). For each integer D≥1 let L(D) count the x in 0≤x&lt;2ʰ for which x and x+D are boundaries and no boundary lies strictly between them. Extend all windows using actual integers. Prove 2B(D+1)=B(D)+B(D+2)+L(D).

Translating two starts by 2ʰ preserves their odd counts and changes each endpoint by a quantity depending on its count. Check periodicity of the boundary test and compare two lists of candidate boundaries shifted by one. Include the empty interior at D=1, windows crossing the seam and lengths exceeding the period. The formula recovers the histogram of constant stretches. Replacing an endpoint at the seam by a cyclic table entry changes the test and cannot refute this version.

</details>

**如何着手**　同时平移两个起点 2ʰ 后，各自的奇步数保持，末点按奇步数增加一个确定量。因此可以检查边界是否周期，随后比较仅差一个位置的两串候选边界。证明要兼顾 D=1 的空内部、窗口跨越周期边沿及 D 大于周期的情形。此等式可以把失败计数变成等值段直方图。若先把末点换成循环表首项，所得负数或失配不能用于反驳真实整数版本。

**纸面推导**

设 $q=2^h$。起点平移 q 时奇重不变，末点增加 $3^{J_h(x)}$，故相邻奇重不同时仍不等，相同时双方增加量相同。边界指示函数因此以 q 为周期。记某整数区间中存在边界的指示数为 U，空区间取零。长度 k 的窗口不恒定恰在其中的 $k-1$ 对相邻位置上有边界。

逐 x 考虑
$$U[x,x+D-1]+U[x+1,x+D]-U[x,x+D]-U[x+1,x+D-1].$$
若内部有边界，四项都是 1，总和为零。否则它等于两端各自的边界指示之和减去两端至少一处为边界的指示，正是两端同为边界的指示。对 $0≤x<q$ 求和，第二项及第四项用周期性将起点移回 x，得到结论。无边界时所有项均为零。若 D 大于 q，则左端边界的平移副本已在内部，故 L 也为零。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let J : ℕ → ℕ → ℕ := fun h x => ((Finset.range h).filter (fun i => V i x % 2 = 1)).card; let P : ℕ → ℕ → ℕ × ℕ := fun h x => (V h x, J h x); ∀ h : ℕ, (let q := 2 ^ h; let B : ℕ → ℕ := fun k => ((Finset.range q).filter (fun x => ∃ i : ℕ, i < k ∧ P h (x + i) ≠ P h x)).card; let A : ℕ → Prop := fun x => P h x ≠ P h (x + 1); ∀ D : ℕ, 0 < D → 2 * B (D + 1) = B D + B (D + 2) + ((Finset.range q).filter (fun x => A x ∧ A (x + D) ∧ ∀ i : ℕ, 0 < i → i < D → ¬ A (x + i))).card))
~~~

</details>

## image-stopped-energy

**奇步数极差首次越界的二阶矩和最大值界**　数学推导　[L-collatz-image-stopped-energy](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-image-stopped-energy)

快捷映射 T 在偶数处减半，在奇数 x 处取 (3x+1)/2。记 Jⱼ(x) 为前 j 个输入中的奇数个数，Rⱼ(x,D) 为 Jⱼ 在从 x 起连续 D 个整数上的极差。取整数 H≥0，D,b≥1。若截至 j 含当日极差一直小于 b，称 x 在 j 仍活跃。Z(x) 为活跃至 H 时的 R\_H(x,D)，否则为 b。于 j,x 处令 R=Rⱼ(x,D)，在 Jⱼ 的最大组与最小组中，数有多少组的第 j 步末点奇偶混合，记为 s，重合组分别计。若两组各有单一奇偶且彼此相反则 I=1，否则 I=0。证明对 x&lt;2ᴴ 的 Z² 之和等于按 0≤j&lt;H 和当天活跃的 x&lt;2ʲ 求和的 2^(H−1−j)((2R+1)s+2I)。又 x&lt;2ᴴ 中在 H 不活跃者的人数乘 b 不超过全部 R\_H 之和。起点均为非负整数。

<details><summary>English statement and starting points</summary>

Let T halve even inputs and send odd x to (3x+1)/2. Let Jⱼ(x) count odd inputs in the first j steps, and let Rⱼ(x,D) be the range of Jⱼ over D consecutive integers starting at x. Fix integers H≥0 and D,b≥1. A start x is active at j if its range stayed below b through day j inclusive. Put Z(x)=R\_H(x,D) if active at H and b otherwise. At j,x write R=Rⱼ(x,D). Let s count how many of the maximum and minimum groups of Jⱼ have mixed endpoint parity on day j, counting coincident groups separately. Set I=1 if each group has a single parity and the two differ, and I=0 otherwise. Prove that the sum of Z² over 0≤x&lt;2ᴴ equals the sum of 2^(H−1−j)((2R+1)s+2I) over 0≤j&lt;H and active 0≤x&lt;2ʲ. Also b times the number inactive at H in 0≤x&lt;2ᴴ is at most the sum of R\_H there.

At date j the two windows separated by 2ʲ have identical odd counts so far and opposite endpoint parities. List the possible changes in range for the two children of each active prefix and expand the sum of squares. Freeze a prefix once it hits b. The result tracks the maximum and detects fluctuations invisible in the first moment. Counting final exceedances alone misses earlier hits followed by a drop and cannot test the identity.

</details>

**如何着手**　在日期 j，起点相差 2ʲ 的两份窗口此前奇重一样，但所有末点的奇偶互换。可先为仍活跃的每一对列出下一天极差的可能增减，再按最低位前缀展开平方和。已经达到 b 的前缀必须固定在 b。这样既能追踪最大极差，也能识别一阶平均看不见的波动。若仅统计最终超过阈值的人数，可能遗漏中途越界后又回落的部分，不能据此反驳恒等式。

**纸面推导**

以 x 的低 j 位为节点，两子是 x 和 $x+2^j$。所有较早奇重只用这些低位。两子窗口在 j 日末点逐项相差奇数 $3^{J_j}$，故奇偶互反。最大组内若有奇则最大值增加一，否则不变，其余组至多追平。同理最小值仅在最小组全奇时增加一。

若 $s=2$，两个子极差均为 $R+1$。若 $s=1$，为 $R+1,R$。若 $s=0$，两组同奇偶时均为 R，异奇偶时为 $R+1,R-1$。最后一种必有 $R≥1$。故两个子极差之和减 $2R$ 为 s，平方和减 $2R^2$ 为 $(2R+1)s+2I$。

初始极差为零，首次达到或超过 b 时恰为 b，因极差每次至多增加一。以后冻结为 b，在这些节点平方和的局部增量为零。把每个节点的局部增量乘 $2^{H-1-j}$ 再相加，中间层恰好抵消，得所求平方和。一次方同理给出 Z 之和为所有活跃节点上 s 的加权和。若不停止则所有节点都贡献非负数 s，故末日真实极差之和至少为 Z 之和。每个不活跃者贡献 b，其余项非负，第二式随即成立。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let J : ℕ → ℕ → ℕ := fun h x => ((Finset.range h).filter (fun i => V i x % 2 = 1)).card; let U : ℕ → ℕ → ℕ → ℕ := fun h x D => (Finset.range D).sup (fun i => J h (x + i)); let L : ℕ → ℕ → ℕ → ℕ := fun h x D => h - (Finset.range D).sup (fun i => h - J h (x + i)); let R : ℕ → ℕ → ℕ → ℕ := fun h x D => U h x D - L h x D; ∀ H D b : ℕ, 0 < D → 0 < b → (let M : ℕ → ℕ → ℕ → Prop := fun j x k => (∃ i : ℕ, i < D ∧ J j (x+i) = k ∧ V j (x+i) % 2 = 0) ∧ (∃ i : ℕ, i < D ∧ J j (x+i) = k ∧ V j (x+i) % 2 = 1); let s : ℕ → ℕ → ℕ := fun j x => (if M j x (U j x D) then 1 else 0) + (if M j x (L j x D) then 1 else 0); let I : ℕ → ℕ → ℕ := fun j x => if s j x = 0 ∧ (∃ i k : ℕ, i < D ∧ k < D ∧ J j (x+i) = U j x D ∧ J j (x+k) = L j x D ∧ V j (x+i) % 2 ≠ V j (x+k) % 2) then 1 else 0; let A : ℕ → ℕ → Prop := fun j x => ∀ i : ℕ, i ≤ j → R i x D < b; let Z : ℕ → ℕ := fun x => if A H x then R H x D else b; ((∑ x ∈ Finset.range (2 ^ H), (Z x) ^ 2) = ∑ j ∈ Finset.range H, 2 ^ (H - 1 - j) * (∑ x ∈ (Finset.range (2 ^ j)).filter (A j), ((2 * R j x D + 1) * s j x + 2 * I j x))) ∧ (b * ((Finset.range (2 ^ H)).filter (fun x => ¬ A H x)).card ≤ ∑ x ∈ Finset.range (2 ^ H), R H x D)))
~~~

</details>

## image-residue-budget

**固定起点低位后的极差增量和异常尺度总数**　数学推导　[L-collatz-image-residue-budget](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-image-residue-budget)

快捷映射 T 在偶数处减半，在奇数 x 处取 (3x+1)/2。记 Jⱼ(x) 为前 j 个输入中的奇数个数，Rⱼ(x,D) 为 Jⱼ 在从 x 起连续 D 个整数上的极差。取整数 0≤a≤h，q=2ᵃ，n=2^(h−a)，0≤r&lt;q。记 W(m) 为 Rₕ(r+iq,mq) 对 0≤i&lt;n 之和，窗口按实际整数延伸。设 G(m)=W(m+1)−W(m)。证明 G 在正整数上不增，且从 m=1 至 n 之和至多为 (h−a)n。再证明对每个实数 c&gt;0，满足 2ᵏG(2ᵏ)&gt;cn 的整数 0≤k≤h−a 至多有 2(h−a)/c 个。

<details><summary>English statement and starting points</summary>

Let T halve even inputs and send odd x to (3x+1)/2. Let Jⱼ(x) count odd inputs in the first j steps, and let Rⱼ(x,D) be the range of Jⱼ over D consecutive integers starting at x. Choose integers 0≤a≤h, q=2ᵃ, n=2^(h−a) and 0≤r&lt;q. Let W(m) be the sum of Rₕ(r+iq,mq) over 0≤i&lt;n, using actual integers for all windows. Write G(m)=W(m+1)−W(m). Prove that G is nonincreasing on positive integers and its sum from m=1 to n is at most (h−a)n. Also prove that for each real c&gt;0 at most 2(h−a)/c integers 0≤k≤h−a satisfy 2ᵏG(2ᵏ)&gt;cn.

With the low a bits fixed, translation by a full block still permutes the chosen residues. Measure the loss on removing the first block and the average range inside one block. For the latter, start with one all-odd and one all-even prefix of length a. Their later parities need not be independent. This bounds the number of scales with large increments. A few exceptionally large values can remain, so this does not supply a constant bound at every scale.

</details>

**如何着手**　固定低 a 位以后，平移一个整块仍遍历原来这批起点。可以分别考察删去最左整块时极差的损失和第一个整块本身的平均极差。后一项可从前 a 步全奇和全偶的两个起点入手，注意它们往后的奇偶未必独立。该题能定位大增量可能集中在哪些尺度。稀少的异常仍可能很高，所以尺度总数估计本身不足以证明逐尺度的常数上界。

**纸面推导**

奇重 $J_h$ 以 $2^h=nq$ 为周期，故在求和中把起点平移 q 只轮换 n 项。于是 G(m) 可逐起点写成保留首块与删去首块的极差之差。若首块最大、最小为 U、L，接下来 m 块的相应值为 u、l，则损失为 $\max(0,U-u)+\max(0,l-L)$。随 m 增长，u 不减而 l 不增，故 G 非负且不增。

每个长 q 的首块都含模 q 为 0 和 $q-1$ 的起点，位置只由 r 决定。前者前 a 步全偶，后者全奇，因为奇步把 $2^j v-1$ 送到 $2^{j-1}3v-1$。a 为零时这两个位置重合。对固定的一个位置，在 $i=0,\ldots,n-1$ 间平均，每个 $a≤j<h$ 的下一位奇偶各半。确实，按 i 的低 $j-a$ 位分组，下一位从 0 换到 1 时起点加 $2^j$，末点增加奇数。故两个位置的 h 步奇重之差平均为 a，不需要独立性。每个首块的极差至少为这个有向差，所以 $W(1)≥an$。当 $m≥n$ 时窗口含完整周期，有全奇与全偶的 h 步输入，故 $W(m)=hn$。相减即得总预算。

对 $1≤k≤h-a$，区间 $2^{k-1}<m≤2^k$ 上 G 的和至少为 $2^{k-1}G(2^k)$。对 k 为零单独取 m 为一。这些区间不交，把异常尺度的贡献相加并用总预算，即得人数界。a 为零时首块为单点，总预算取等。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let J : ℕ → ℕ → ℕ := fun h x => ((Finset.range h).filter (fun i => V i x % 2 = 1)).card; let U : ℕ → ℕ → ℕ → ℕ := fun h x D => (Finset.range D).sup (fun i => J h (x + i)); let L : ℕ → ℕ → ℕ → ℕ := fun h x D => h - (Finset.range D).sup (fun i => h - J h (x + i)); let R : ℕ → ℕ → ℕ → ℕ := fun h x D => U h x D - L h x D; ∀ h a r : ℕ, a ≤ h → r < 2 ^ a → (let q : ℕ := 2 ^ a; let n : ℕ := 2 ^ (h - a); let W : ℕ → ℕ := fun m => ∑ i ∈ Finset.range n, R h (r + i * q) (m * q); let G : ℕ → ℕ := fun m => W (m + 1) - W m; (∀ m : ℕ, 0 < m → G (m + 1) ≤ G m) ∧ ((∑ i ∈ Finset.range n, G (i + 1)) ≤ (h - a) * n) ∧ (∀ c : ℝ, 0 < c → c * (((Finset.range (h - a + 1)).filter (fun k => (2 : ℝ) ^ k * G (2 ^ k) > c * n)).card : ℝ) ≤ 2 * ((h - a : ℕ) : ℝ))))
~~~

</details>
