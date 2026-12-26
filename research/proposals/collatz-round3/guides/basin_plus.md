# 从相邻起点到全体有序对

[全辑索引](../README.md) · [两名访客能否在同一天相遇](basin.md) · [同日相遇的有限覆盖与移动目标](basin_extra.md)

本页列出数学题面和研究提示。折叠的 Lean 部分是需要证明的命题类型。条件定理只证明显式前提下的结论。

- [任取一条轨道的同日相遇人数及无重复分支](#basin-uniform-classes)　条件定理
- [全体相遇率的一半门槛与到达一](#basin-half-criterion)　条件等价定理
- [两种首达计数的非共振相位抵消](#basin-joint-characters)　条件定理
- [同日同奇步数相遇的两项整数判别](#basin-clock-defect)　等价定理
- [仅以周期目标的访客下密度判别周期点有界](#basin-cycle-quantile)　条件等价定理
- [共振线上复权和的模长损失至多为二次量](#basin-resonance-loss)　条件定理

快捷映射 $T$ 偶数减半，正奇数 $x$ 取 $(3x+1)/2$。$T^0$ 为恒等。对正整数，$x\sim y$ 表示存在同一非负时间使二者相遇，$x\approx y$ 允许两次迭代的时间不同。确定性使两个关系都传递。例如两次相遇用到中间轨道的两个日期时，把较早一对同时推迟到中间轨道较晚的那一天即可。称前者的等价类为同步类，后者的等价类为分量。两种关系都容许起点本身。周期 $p$ 指轨道发生重复的最小正时差，永不重复取 0。访客指轨道访问给定目标的起点。计数前缀统一为 $[1,X]$。

相邻起点能同日相遇的高比例有公开的更强输入。[整段强同步三次对数界](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/05188fde2b8b58a28586ae8ee7c94ed7e1f78602/lean/Conjectures/Collatz/BasinAnchor/Cubic.lean#L57) 在长度 2 时，同时保留第 $h$ 步末值和此前奇输入数。两项均相同的性质以 $2^h$ 为周期。因为起点增加 $v2^h$ 时，第 $j$ 步末值增加 $v2^{h-j}3^{q_j}$，其中 $q_j$ 数前 $j$ 步奇输入，$j<h$ 时增量为偶，可逐步归纳。按完整周期和一个剩段计数，永不相遇的相邻边至多 $O(X/\sqrt h)+2^h$ 条。按精度先固定 $h$ 再增大 $X$ 即可。另一输入是[固定奇单位目标的正下密度](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a2d42745af38634255231671521f2cec9a9661ce/lean/Conjectures/Collatz/BasinUnitDensity.lean#L14)，常数可依目标。各条件命题明确列出所需假设。

下文反复用到的幂逼近仅需初等事实。对任意正整数 $m$ 和给定余数 $a_0,b_0$，可使 $2^a/3^b$ 任意接近 1，其中 $a,b$ 为任意大正整数，且分别属于指定的模 $m$ 余类。令 $\alpha=\ln 2/\ln 3$，两种正整数幂不能相等，故 $\alpha$ 无理。抽屉原理给出正整数 $d$ 使 $d\alpha$ 模 1 为 $\pm\delta$，其中 $0<\delta$ 任意小。从任意起始位置走 $0,\ldots,\lfloor1/\delta\rfloor$ 个这样的步长即可覆盖精度为 $\delta$ 的圆周网。因此可令 $u\alpha+(a_0\alpha-b_0)/m$ 任意接近某整数 $v$，且 $u,v$ 任意大，取 $a=a_0+mu,b=b_0+mv$ 即可。对任意集合，两个正前缀 $Y\le Z$ 中的比例差至多 $(Z-Y)/Z$，这是按前 $Y$ 项和后 $Z-Y$ 项分组的加权平均。

### 从统一估计读取任意阶的相遇概率

假设永不同日相遇的相邻对数为 $o(X)$，则下文 basin-uniform-classes 给出 $U(x,X)=W(x,X)/p(x)+o(X)$，误差对所有 $x$ 同时成立，无重复时主项为零。以下仅用这一结论。固定 $j\ge2$，由 $[1,X]$ 等概率独立取 $j$ 个起点，允许重复。令 $N_C$ 数进入终圈 $C$ 的起点，$p_C$ 是其最小周期。则所有起点能在同一天相遇的概率是
$$\sum_C \frac{(N_C/X)^j}{p_C^{j-1}}+o(1).$$
每个 $X$ 只需取 $N_C>0$ 的圈。事实上先选第一个起点 $x$，其余起点分别和它同日相遇即足够，取各对日期最大值就使全部相遇。故所求为 $(U(x,X)/X)^{j-1}$ 对 $x$ 的平均。用一致估计替换底数，因 $[0,1]$ 上 $j-1$ 次幂的利普希茨常数是 $j-1$，平均误差仍为 $o(1)$。在每只圈上汇总就得公式。未入圈的起点已在替换时给零主项，无须假设每条轨道入圈。

取 $j=3$ 即得三元组结论。若只在最小周期为同一 $p$ 的起点中抽两人，令其总数为 $N$，且最终有 $N\ge cX$，则同样限制求和后除以 $(N/X)^2$，相遇概率为 $p^{-1}\sum_{C:p_C=p}(N_C/N)^2+o(1)$。即使周期相同，异圈之间也没有相遇项。

### 方格抽样的直接用法

把 $[1,kL]$ 分成等长格，先称第 $h$ 日各点末值不全相同的格为坏格，数为 $b$。每格任选一代表，对某个正目标 $t$ 数两者都是访客且能同日相遇的有序对，全体与代表的计数分别为 $E,E_*$。删去坏格和碰到 $[1,t2^h]$ 的格。余格内所有点访问真值相同且相互同步，故任意两个余格间的 $L^2$ 项可用代表精确替代。删去的每格涉及至多 $2kL^2$ 项，得
$$|E-L^2E_*|\le2kL^2(b+\lceil t2^h/L\rceil).$$
无需单目标限制时也可直接比较终圈周期的经验分布，无重复记零。固定格长，每个最小重复时差不恒定的格都含一条永不同步的相邻边，在相邻不同步数为 $o(kL)$ 时其占比是 $o(1)$。随机取一格，再把格内随机点和代表配对，任一周期事件的概率差都至多是这样的格占比，故总变差趋零。

假设 basin-moving-cells 所列的整段强同步界与格长增长条件均成立，若再假设目标 1 的访客有正下密度和首达方格均分，则取每个完整格的任意代表，在能到 1 的代表中，首达日期两种奇偶各占 $1/2+o(1)$。理由是对两行分别用首达记录迁移，乘回格长后的计数各差 $o(k)L+O(L)=o(X)$，再用正下密度作分母。这里首达方格均分指对每个固定模数，两坐标落入各余类对的访客比例都趋向该模数平方的倒数。

## basin-uniform-classes

**任取一条轨道的同日相遇人数及无重复分支**　条件定理　[L-collatz-basin-uniform-classes](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-basin-uniform-classes)

快捷 T 偶数减半、奇数 n 取 (3n+1)/2。假设 1≤n≤X 中，n 与 n+1 永远不能在同一步相遇的 n 有 o(X) 个。给正整数 x，U 数 [1,X] 中与 x 在某一共同步数相遇的起点，W 数允许步数不同也能相遇的起点，步数可为零。令 p 为 x 轨道重复的最小正时差，无重复取 0。证明任给 ε&gt;0，所有充分大整数 X 上对全部正整数 x 同时成立 |U−W/p|≤εX，其中 p=0 时整项 W/p 按零计。

<details><summary>English statement and starting points</summary>

The shortcut T halves evens and sends odd n to (3n+1)/2. Suppose only o(X) integers n in [1,X] have n and n+1 never meeting at equal times. For any positive integer x let U count starts in [1,X] meeting x at equal times, and W those meeting x with possibly different times. Allow zero times. Let p be the least positive repeat gap on the trajectory of x, or zero if it never repeats. Prove that for each ε&gt;0 and all sufficiently large integer X one has |U−W/p|≤εX simultaneously for every positive integer x, interpreting the entire term W/p as zero when p=0.

Fixed target estimates do not justify summing over arbitrarily many cycles. Work with equivalence classes for equal time meetings and compare their masses in doubled and tripled prefixes. For large periods and trajectories without repeats use several distinct close power approximations to produce disjoint classes. Then treat the finitely many small periods by prescribed residues. The absolute error must be uniform in x without a density assumption on each component. This is an input to the half threshold for all pairs.

</details>

**如何着手**　固定目标的访客比例不控制后选轨道，尤其无法直接累加含无穷多圈的估计。先把同日相遇看成等价关系，观察每个类在二倍和三倍前缀中的质量变化。对长周期及无重复轨道，用若干互异的近似幂产生很多分离的类。只剩有限种短周期时再按余类比较。交付需给出对 x 一致的绝对误差，不要求每个分量有正密度。此估计用于判定全体配对能否接近一半。

**纸面推导**

令 $[x]$ 为同步类，$S[x]=[Tx]$。它是置换，逆映射为 $[x]\mapsto[2x]$。这两映射都保持等价关系，且 $T(2x)=x$，$2T(x)$ 和 $x$ 在一步后相遇。分量就是该置换轨道中各类的并。事实上异日相遇等价于两个类在分别平移若干次后相等。又 $S^d[x]=[x]$ 对正 $d$ 等价于存在日期 $k$ 使 $T^{k+d}x=T^kx$，故置换最小周期正是 $p$，无重复时所有平移互异。

令 $M_X(C)$ 为同步类 $C$ 在前缀中的占比。除 $o(X)$ 行外，对 $1\le n\le X$ 有
$$[2n-1]=[2n]=S^{-1}[n],\qquad [3n-2]=[3n-1]=[3n]=[n].$$
第一组取相邻边，第二组先对第一组的奇项作用 $S$，再取两侧相邻边。例外行不依赖 $C$，所以
$$M_{2X}(C)=M_X(SC)+o(1),\qquad M_{3X}(C)=M_X(C)+o(1)$$
对全部类一致成立。固定 $a,b>0$ 后迭代并比较两个前缀，得
$$|M_X(S^a C)-M_X(C)|\le |2^a-3^b|/\max(2^a,3^b)+o(1).$$

给定 $\varepsilon>0$，取 $R>4/\varepsilon$ 个不同的正整数 $a_i$ 各配 $b_i$，使上式常数项均小于 $\varepsilon/4$，幂逼近见前言。令 $P=\max a_i$。对 $p>P$ 或 $p=0$，$S^{a_i}C$ 两两不同，故充分大 $X$ 时 $M_X(C)\le1/R+\varepsilon/2$。而目标分量占比除以周期至多 $1/R$，无重复时目标值取零。两者非负，差的绝对值小于 $\varepsilon$。

对 $1\le p\le P$，每个模 $p$ 余类各选一对同样精度的幂，使 $a$ 取该余类。选择只有有限次，故有统一起效点。上述比较给同一分量的 $p$ 项占比均与 $M_X(C)$ 相差至多 $\varepsilon/2$，取平均即得 $W/(pX)$。全程不求和无穷多个误差，也不要求 $W/X$ 有极限。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let S : ℕ → ℕ → Prop := fun x y => ∃ k : ℕ, Tn k x = Tn k y; let J : ℕ → ℕ → Prop := fun x y => ∃ i j : ℕ, Tn i x = Tn j y; let U : ℕ → ℕ → ℝ := fun x X => (cnt X (fun i => S x (i + 1)) : ℝ); let W : ℕ → ℕ → ℝ := fun x X => (cnt X (fun i => J x (i + 1)) : ℝ); let ret : ℕ → ℕ → Prop := fun t p => 0 < p ∧ ∃ a : ℕ, Tn (a + p) t = Tn a t; let per : ℕ → ℕ → Prop := fun t p => (p = 0 ∧ ∀ d : ℕ, ¬ ret t d) ∨ (ret t p ∧ ∀ d : ℕ, d < p → ¬ ret t d); (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X → (cnt X (fun i => ¬ S (i + 1) (i + 2)) : ℝ) ≤ ε * X) → (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X x p : ℕ, N ≤ X → 0 < x → per x p → |U x X - (if p = 0 then 0 else W x X / (p : ℝ))| ≤ ε * X))
~~~

</details>

## basin-half-criterion

**全体相遇率的一半门槛与到达一**　条件等价定理　[L-collatz-basin-half-criterion](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-basin-half-criterion)

快捷 T 偶数减半、奇数 n 取 (3n+1)/2。U(x) 数 [1,X] 中与正整数 x 同一步相遇的起点，W(x) 数允许日期不同的相遇起点，p(x) 是其最小正重复时差。假设 U(x)=W(x)/p(x)+o(X) 对全部 x 一致成立，无重复时主项取零。又设每个不被 3 整除的正奇数目标，都有正下自然密度的起点访问它。证明全体正整数最终访问 1，当且仅当对每个 ε&gt;0，有任意大的正整数 X 使 [1,X] 中至少 (1/2−ε)X² 个有序对同一步相遇。允许零步和对角线。

<details><summary>English statement and starting points</summary>

The shortcut T halves evens and sends odd n to (3n+1)/2. For positive x let U(x) count starts in [1,X] meeting x at equal times, W(x) count starts in [1,X] meeting x at possibly different times, and p(x) be its least positive repeat gap. Assume U(x)=W(x)/p(x)+o(X) uniformly over all x, taking the main term as zero without repeats. Suppose every positive odd target coprime to three is visited by a set of positive lower natural density. Prove that every positive start visits 1 if and only if, for each ε&gt;0, arbitrarily large positive integers X have at least (1/2−ε)X² ordered pairs in [1,X] meeting at equal times. Allow time zero and diagonal pairs.

Adjacent synchronization can supply the first hypothesis, and a lower density theorem is available for each fixed odd target coprime to three. Split the prefix into starts that reach 1 and those that do not. Follow a counterexample to an admissible odd target so that the second part retains positive share. Use absence of positive fixed points to bound the number of possible partners for each start. Also prove the reverse implication. Even a single additional cycle would force a strict gap from the threshold.

</details>

**如何着手**　相邻起点的同步估计可用于证明第一项假设，固定奇单位访问的正下密度也已有证明。先把前缀分成能到 1 和不能到 1 的两部分。若有反例，沿其轨道找一个奇单位，以保证后一部分占比不会趋零。再用没有正不动点限制每一条轨道的相遇人数。须同时交付全体到 1 时的反向估计。这里即使只多一只非平凡圈，也会与门槛产生正间隔。

**纸面推导**

把能到 1 和不能到 1 的前缀人数记为 $A,B$。异部之间连异日相遇都不可能。若能到 1，整条轨道的分量即到 1 的起点集，最小正重复时差为 2，因为终圈 $1,2$ 有最小周期 2。于是这部分每个起点的同日伙伴有 $A/2+o(X)$ 个。另一部分有 $W\le B$。不存在正不动点，故凡有重复均有 $p\ge2$，无重复者主项为零。这部分每个起点至多有 $B/2+o(X)$ 个同日伙伴。误差一致，可对全部起点求和，得到
$$A^2/2+o(X^2)\le H(X)\le (A^2+B^2)/2+o(X^2)=X^2/2-AB+o(X^2).$$

若全部到 1，则 $A=X$，相遇率趋于 $1/2$。若有反例，先除尽 2，作一次奇步得到模 3 余 2 的数，再除尽 2，得到不被 3 整除的正奇数 $t$，它仍不能到 1。访问该 $t$ 的起点均在第二部分。对目标 1 和这个固定 $t$ 分别用正下密度，得充分大时 $A\ge cX,B\ge dX$，$c,d>0$。取 $\varepsilon=cd/3$，由上界知所有充分大前缀都不合格。无需对所有奇单位共用同一下密度。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let S : ℕ → ℕ → Prop := fun x y => ∃ k : ℕ, Tn k x = Tn k y; let J : ℕ → ℕ → Prop := fun x y => ∃ i j : ℕ, Tn i x = Tn j y; let U : ℕ → ℕ → ℝ := fun x X => (cnt X (fun i => S x (i + 1)) : ℝ); let W : ℕ → ℕ → ℝ := fun x X => (cnt X (fun i => J x (i + 1)) : ℝ); let ret : ℕ → ℕ → Prop := fun t p => 0 < p ∧ ∃ a : ℕ, Tn (a + p) t = Tn a t; let per : ℕ → ℕ → Prop := fun t p => (p = 0 ∧ ∀ d : ℕ, ¬ ret t d) ∨ (ret t p ∧ ∀ d : ℕ, d < p → ¬ ret t d); let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let F : ℕ → ℕ → ℝ := fun t X => (cnt X (fun i => R (i + 1) t) : ℝ); let good : ℕ → Prop := fun t => 0 < t ∧ t % 2 = 1 ∧ t % 3 ≠ 0; let H : ℕ → ℝ := fun X => ∑ i ∈ Finset.range X, U (i + 1) X; (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X x p : ℕ, N ≤ X → 0 < x → per x p → |U x X - (if p = 0 then 0 else W x X / (p : ℝ))| ≤ ε * X) → (∀ t : ℕ, good t → (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → c * X ≤ F t X)) → ((∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ X : ℕ, 0 < X ∧ N ≤ X ∧ (1 / 2 - ε) * (X : ℝ) ^ 2 ≤ H X) ↔ (∀ x : ℕ, 0 < x → R x 1)))
~~~

</details>

## basin-joint-characters

**两种首达计数的非共振相位抵消**　条件定理　[L-collatz-basin-joint-characters](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-basin-joint-characters)

快捷 T 偶数减半、奇数 n 取 (3n+1)/2。假设任给 η&gt;0 可固定非负整数 h，使所有充分大 Y 中，至多 ηY 个 1≤n≤Y 的相邻对 n,n+1 在第 h 步的末值或此前奇输入数不同。取模长为 1 的复数 z,w，假设不存在实数 λ 同时满足 z=exp(iλ ln 2) 和 w=exp(−iλ ln 3)。对正目标 t，取 [1,X] 中各访客首次到 t 的步数 u 和此前奇输入数 a，允许零步。证明任给 ε&gt;0 存在自然数 K，使对全部 t 和整数 X≥Kt 都有 |∑zᵘwᵃ|≤εX，和只取访客。

<details><summary>English statement and starting points</summary>

The shortcut T halves evens and sends odd n to (3n+1)/2. Suppose that for every η&gt;0 a fixed nonnegative integer h makes at most ηY adjacent pairs n,n+1 with 1≤n≤Y differ in endpoint or odd input count after h steps for all sufficiently large Y. Let complex z,w have modulus one and assume no real λ satisfies both z=exp(iλ ln 2) and w=exp(−iλ ln 3). For a positive target t record the first hitting time u and preceding odd input count a of each visitor in [1,X], allowing time zero. Prove that for every ε&gt;0 there is a natural K such that |∑zᵘwᵃ|≤εX over visitors for every t and integer X≥Kt.

Finite residue equidistribution directly covers roots of unity. For general unit weights compare the doubled and tripled prefix sums and suppose a sequence of normalized sums stays away from zero. Examine changes of phase near zero logarithmic dilation and test continuity of a character on a dense additive subgroup. Keep moving targets and errors relative to the whole prefix. This approach does not decide whether cancellation persists in the excluded one parameter family.

</details>

**如何着手**　有限余类均分只能直接处理两个权都是单位根的情形。对一般单位圆权，先比较二倍和三倍前缀中的和，再假设有一列归一化的和不趋零。考察对数伸缩量为零附近的相位变化，判断是否会给稠密加法子群上的连续特征。交付应保留移动目标及误差相对整个前缀的量词。被排除的一维共振族可能仍有抵消，此处没有对这族作正反结论。

**纸面推导**

给每个起点赋权 $f(x)=z^u w^a$，未访问取零。令 $J_X=X^{-1}\sum_{x\le X}f(x)$。误差均对 $X/t\to\infty$ 一致。固定 $\eta$ 后选假设给出的 $h$。若 $x>2^h t$，则任何 $j\le h$ 都有 $T^jx\ge x/2^j>t$。故在此界外，同末点同奇输入数的相邻点权重相同，包括不访问者。

逐行取 $1\le n\le X$，去掉 $2n-1\le2^ht$ 的行和 $2n-1,2n$ 强同步失败的行。余行有 $f(2n-1)=f(2n)=zf(n)$，而 $T(2n-1)=3n-1$ 给 $f(3n-1)=w^{-1}f(n)$。再删去 $3n-2,3n-1,3n$ 两条相邻边有强同步失败的行，其余三项相同。总共删除至多 $2^ht+5\eta X$ 行，因比较的相邻边分别属于长度 $2X$ 和 $3X$ 的统计。各项模长至多 1，令 $X/t$ 足够大并让 $\eta$ 任意小，得
$$J_{2X}=zJ_X+o(1),\qquad J_{3X}=w^{-1}J_X+o(1).$$

若所求结论不成立，则有 $X/t\to\infty$ 的序列使 $|J_X|\ge c>0$。设 $D=\mathbb Z\ln2+\mathbb Z\ln3$，定义 $\chi(a\ln2+b\ln3)=z^a w^{-b}$。两对数比无理，故表示唯一，且 $D$ 稠密，后者由前言的任意小非零差及其整数倍得到。将任意整数 $a,b$ 分成正负部分 $a_+-a_-,b_+-b_-$，比较前缀 $2^{a_+}3^{b_+}X$ 和 $2^{a_-}3^{b_-}X$。固定指数后反复使用两式。两前缀的复平均之差至多是相对长度差的两倍，因被平均项模长至多 1。沿序列取极限上界给
$$c|\chi(d)-1|\le 2(1-\exp(-|d|))\le2|d|,\qquad d=a\ln2+b\ln3.$$
于是 $\chi$ 一致连续，沿稠密集上收敛列唯一延拓成实直线到单位圆的连续同态，乘法等式由连续性保留。

为说明延拓的形状，在零附近小开区间取连续辐角 $\theta$，使 $|\theta|<\pi/4$。当 $s,t,s+t$ 都在区间时，$\theta(s+t)-\theta(s)-\theta(t)$ 为 $2\pi$ 的整倍数且绝对值小于 $2\pi$，故为零。固定区间内正 $r$，先等分再相加，在区间内每个有理倍 $qr$ 上得 $\theta(qr)=q\theta(r)$，负倍用取反。连续性给区间内 $\theta(t)=\lambda t$，$\lambda=\theta(r)/r$。任意实数除以足够大正整数便进入该区间，再用同态性，得全局 $\chi(t)=\exp(i\lambda t)$。在 $\ln 2,\ln3$ 处代入即得被排除的共振，矛盾。

共振中 $(1,1)$ 对目标 1 在正下密度输入下确实不能抵消。上述论证没有断言其他共振参数也失败。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let q : ℕ → ℕ → ℕ := fun h x => ∑ i ∈ Finset.range h, (Tn i x % 2); let V : ℕ → ℕ → ℕ := fun h X => cnt X (fun i => Tn h (i + 1) ≠ Tn h (i + 2) ∨ q h (i + 1) ≠ q h (i + 2)); let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let F : ℕ → ℕ → ℝ := fun t X => (cnt X (fun i => R (i + 1) t) : ℝ); let angle : ℝ → ℂ := fun a => Complex.exp ((a : ℂ) * Complex.I); let u : ℕ → ℕ → ℕ := fun x t => if h : R x t then Nat.find (show ∃ k : ℕ, Tn k x = t from h) else 0; let J : ℂ → ℂ → ℕ → ℕ → ℂ := fun z w t X => ∑ i ∈ Finset.range X, if R (i + 1) t then z ^ (u (i + 1) t) * w ^ (q (u (i + 1) t) (i + 1)) else 0; (∀ ε : ℝ, 0 < ε → ∃ h N : ℕ, ∀ X : ℕ, N ≤ X → (V h X : ℝ) ≤ ε * X) → ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → (¬ ∃ a : ℝ, z = angle (a * Real.log 2) ∧ w = angle (-(a * Real.log 3))) → ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ t X : ℕ, 0 < t → K * t ≤ X → ‖J z w t X‖ ≤ ε * X)
~~~

</details>

## basin-clock-defect

**同日同奇步数相遇的两项整数判别**　等价定理　[L-collatz-basin-clock-defect](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-basin-clock-defect)

快捷 T 偶数减半，奇数 n 取 (3n+1)/2。两个正起点各自访问同一个正目标 t，首达记录 (u,a) 是首次到 t 的步数和该步之前的奇输入个数，可为零。设 t 的轨道有重复，最小正重复时差为 p。任选 h≥0 使 Tʰ⁺ᵖt=Tʰt，从 Tʰt 起一周的奇输入数为 w。令 g=gcd(p,w)，任选整数 b,c 满足 bp+cw=g。证明两起点能在同一非负步数末值相同且此前奇输入数相同，当且仅当两人的 (wu−pa)/g 与 (bu+ca) mod g 分别相等。

<details><summary>English statement and starting points</summary>

The shortcut T halves evens and sends odd n to (3n+1)/2. Two positive starts visit the same positive target t. For each record the first hitting time u and preceding odd input count a, allowing zero. Suppose the orbit from t repeats with least positive repeat gap p. Choose any h≥0 with Tʰ⁺ᵖt=Tʰt and let w count odd inputs in one period from Tʰt. Put g=gcd(p,w) and take any integers b,c with bp+cw=g. Prove that equal endpoints and equal odd input counts at some common nonnegative time are possible precisely when both records agree on (wu−pa)/g and on (bu+ca) modulo g.

Equal time meetings force the first visit times to differ by a multiple of the terminal period. Shift a meeting into the periodic tail and count the extra odd inputs there. Express the difference of records as an integer multiple of the period vector. When the entries share a factor the first integer alone does not establish divisibility by the full vector. Use the residue to settle this. Include sufficiency and every allowed choice of Bezout coefficients. The test recovers strong synchronization classes from a first visit table.

</details>

**如何着手**　已知只要同日相遇，首达时差就必须是终圈周期的倍数。这里同时追踪多走几周所增加的奇步数。可先把相遇推迟到周期尾，再把记录差写成整周向量的整数倍。若周期和奇步数不互素，只比较第一个整数不足以完成一般的整除论证，第二个余数用于区分倍数。交付包括充分性和任意贝祖系数的有效性。此判别可在一份首达表上还原强同步分组。

**纸面推导**

写两份记录为 $(u,a),(v,e)$。可交换两人使 $v\ge u$。若同日同奇步数相遇，则该性质以后一直保持。推迟到 $k\ge v+h$，可知在 $t$ 的周期尾上 $v-u$ 为重复时差。用 $p$ 除得余数，正余数会给更小的正重复时差，故 $v-u=jp$。比较两人从 t 起走的步数，较早首达者多出的末尾 $jp$ 步全在周期尾，上有 $jw$ 个奇输入。于是 $e-a=jw$。反向若两式成立，在 $k=v+h$ 日就既有相同末值又有相同奇输入数。故所需条件正是记录差为 $(p,w)$ 的整倍数。

令 $P=p/g,Q=w/g$，有 $bP+cQ=1$。记差为 $(r,s)$。第一项相等给 $Qr=Ps$，于是 $P(br+cs)=r$ 且 $Q(br+cs)=s$。第二项相等当且仅当 $g$ 整除 $br+cs$，两者合用给 $(r,s)$ 为 $(p,w)$ 的整倍数。反向代入即得。因 $p>0$，$g$ 非零，第一项比较可等价地省去共同除数。

例如 $t=1$ 时 $(p,w)=(2,1)$，只须比较 $u-2a$。在抽象向量 $(4,2)$ 上，差 $(2,1)$ 会通过第一项却不通过第二项。这是整除边界示例，未断言存在这种真圈。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let q : ℕ → ℕ → ℕ := fun h x => ∑ i ∈ Finset.range h, (Tn i x % 2); let fstHit : ℕ → ℕ → ℕ → Prop := fun x t k => Tn k x = t ∧ ∀ j : ℕ, j < k → Tn j x ≠ t; let ret : ℕ → ℕ → Prop := fun t p => 0 < p ∧ ∃ a : ℕ, Tn (a + p) t = Tn a t; let per : ℕ → ℕ → Prop := fun t p => (p = 0 ∧ ∀ d : ℕ, ¬ ret t d) ∨ (ret t p ∧ ∀ d : ℕ, d < p → ¬ ret t d); ∀ t x y u v p h : ℕ, 0 < t → 0 < x → 0 < y → fstHit x t u → fstHit y t v → per t p → 0 < p → Tn (h + p) t = Tn h t → (let w := q p (Tn h t); let g := Nat.gcd p w; ∀ b c : ℤ, b * (p : ℤ) + c * (w : ℤ) = (g : ℤ) → ((∃ k : ℕ, Tn k x = Tn k y ∧ q k x = q k y) ↔ ((w : ℤ) * (u : ℤ) - (p : ℤ) * (q u x : ℤ) = (w : ℤ) * (v : ℤ) - (p : ℤ) * (q v y : ℤ) ∧ (b * (u : ℤ) + c * (q u x : ℤ)) % (g : ℤ) = (b * (v : ℤ) + c * (q v y : ℤ)) % (g : ℤ)))))
~~~

</details>

## basin-cycle-quantile

**仅以周期目标的访客下密度判别周期点有界**　条件等价定理　[L-collatz-basin-cycle-quantile](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-basin-cycle-quantile)

快捷 T 将偶数减半，奇数 n 送到 (3n+1)/2。F(t,X) 是 [1,X] 中能在某个非负步数到达正目标 t 的起点数。假设每个不被 3 整除的正奇数 t 都有常数 cₜ&gt;0，使所有充分大整数 X 满足 F(t,X)≥cₜX。证明全体正周期点有共同上界，当且仅当存在同一个实数 δ&gt;0，使对每个正周期点 t 都有起效点 Nₜ，从此每个整数 X≥Nₜ 都满足 F(t,X)≥δX。周期点指有正返回时间的点。

<details><summary>English statement and starting points</summary>

The shortcut T halves evens and sends odd n to (3n+1)/2. Let F(t,X) count starts in [1,X] that reach the positive target t after some nonnegative number of steps. Assume every positive odd t coprime to three has a constant cₜ&gt;0 with F(t,X)≥cₜX for all sufficiently large integers X. Prove that all positive periodic points are bounded if and only if a single real δ&gt;0 works for each positive periodic target t in F(t,X)≥δX for all integers X≥Nₜ with a cutoff depending on t. A periodic point has a positive return time.

Positive lower density is available for each admissible odd target with a target dependent constant. Check that all points of one cycle have the same visitors. Then take one target per cycle and pass the cutoffs for any finite selection simultaneously. Explain why a common cutoff is unnecessary and why the result gives only finitely many cycles. Existence of a common density bound still needs independent proof. Orbits without repeats need never enter these cycles, so the criterion isolates boundedness of periodic points.

</details>

**如何着手**　已有逐奇单位目标的正下密度结论，常数尚可依赖目标。先判定同圈各点的访客集是否相同，再从不同圈各取一个目标，把任意有限批的起效点一并超过。交付应说明为何阈值无须统一，以及为什么只得到有限多圈。只要断言统一下界存在就仍缺独立证明。即使另有永不重复的轨道，本判据也不要求这类轨道命中任何圈，因而专门对接周期点有界。

**纸面推导**

每个正圈都含奇数，否则只有减半，不能回返。某个奇步的输出模 3 余 2，此后每次奇步有同一特征，减半也保持不被 3 整除。绕行至一奇点便得到所需奇单位。同一圈上的任意两点都彼此访问，故访客集相同。于是按假设每只正圈有一个对其全体点适用的正下界。若全体周期点有界，只有有限多个圈，对其下界取最小即可，平凡圈保证非空。

反向任取 $k$ 只不同圈，各选一个目标。若一个起点访问两个目标，较早访问后永远留在该圈，故两圈相同。于是这 $k$ 个访客集两两不交。取正 $X$ 同时超过这有限多个起效点，得 $k\delta X\le X$。因此无法选出超过 $1/\delta$ 只圈，全部周期点为有限多个有限集的并，必有共同上界。这一方向甚至不需要逐奇单位的假设。

对不同目标若只分别给无界好前缀列，取共同起效点的步骤就不再成立。得到的等价判据允许存在不入圈的起点。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let F : ℕ → ℕ → ℝ := fun t X => (cnt X (fun i => R (i + 1) t) : ℝ); let good : ℕ → Prop := fun t => 0 < t ∧ t % 2 = 1 ∧ t % 3 ≠ 0; let cyc : ℕ → Prop := fun t => 0 < t ∧ ∃ k : ℕ, 0 < k ∧ Tn k t = t; (∀ t : ℕ, good t → (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → c * X ≤ F t X)) → ((∃ M : ℕ, ∀ x k : ℕ, x ≥ 1 → k > 0 → Tn k x = x → x ≤ M) ↔ (∃ δ : ℝ, 0 < δ ∧ ∀ t : ℕ, cyc t → ∃ N : ℕ, ∀ X : ℕ, N ≤ X → δ * X ≤ F t X)))
~~~

</details>

## basin-resonance-loss

**共振线上复权和的模长损失至多为二次量**　条件定理　[L-collatz-basin-resonance-loss](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-basin-resonance-loss)

快捷 T 偶数减半，奇数 n 取 (3n+1)/2。假设存在实数 1&lt;r&lt;2、C&gt;0，对任一有限正整数集 S，只要至多一个点没有来自 S 的一步前驱，每个非负整数 h 都有 |S∩[1,2ʰ]|≤Crʰ+h(h+1)。对 [1,X] 中能到正目标 t 的起点，记 u 为首达步数、a 为此前奇输入数，允许零步。F 为这些起点数。证明存在统一实数 B&gt;0，使每个实数 λ、正整数 t 和非负整数 X 均满足 |∑exp(iλ(u ln 2−a ln 3))|≥F−Bλ²X，和只取能到 t 的起点。

<details><summary>English statement and starting points</summary>

The shortcut T halves evens and sends odd n to (3n+1)/2. Assume constants 1&lt;r&lt;2 and C&gt;0 such that every finite set S of positive integers in which at most one element lacks a one step predecessor from S satisfies |S∩[1,2ʰ]|≤Crʰ+h(h+1) for every nonnegative integer h. For each start in [1,X] visiting positive t let u be the first hitting time and a the preceding odd input count, allowing zero. Write F for the number of visitors. Prove that one real B&gt;0 gives |∑exp(iλ(u ln 2−a ln 3))|≥F−Bλ²X for every real λ, positive integer t and nonnegative integer X, summing over visitors only.

The counting lemma with a mass deficit gives the hypothesis for indicator weights. Expand a trajectory up to its first hit and split the phase into a logarithmic height difference and corrections from odd inputs. Bound their sum by dyadic layers and align all terms by one phase depending only on X,t,λ. Obtain a quadratic loss even though a termwise distance estimate gives only a linear loss. For positive lower density this rules out cancellation along an interval of resonant parameters near zero. The bound can be ineffective for distant frequencies or sparse targets.

</details>

**如何着手**　有亏损的计数引理取示性权后可提供题设。先沿首达轨道展开乘积，把相位分成首尾高度的对数差和每次奇输入的校正项。用二进分层统一限制校正和，再对齐一个只依赖 X,t,λ 的公共相位。交付需要二次量而非逐项三角不等式给出的线性量。对正下密度目标，这会说明原点附近一段共振频率均不抵消。对远离原点的频率或稀薄目标，所得下界可能无效。

**纸面推导**

设正起点 $x$ 首次在 $u$ 步到达 $t$，$x_j=T^jx$。整段 $x_0,\dots,x_u$ 两两不同，否则把较晚的重复点推到终点即可在更早日期得到 $t$。去掉终点取 $S=\{x_j:0\le j<u\}$，除首项外各点都有来自 S 的前驱，零步给空集。于是
$$\sum_{j<u}\frac1{x_j}\le\sum_{h\ge0}2^{-h}\bigl(Cr^{h+1}+(h+1)(h+2)\bigr)=D<\infty.$$
这里按 $2^h\le x_j<2^{h+1}$ 分组，$r<2$ 保证收敛。沿每步取对数并求和，得
$$u\ln2-a\ln3=\ln(x/t)+e_x,\qquad
e_x=\sum_{j<u,\ x_j\ {\rm odd}}\ln(1+1/(3x_j))\in[0,D/3].$$

$X=0$ 时两边都为零。若 $X>0$，把和乘以模长为一的 $\exp(-i\lambda\ln(X/t))$，取实部作为模长的下界。利用 $\cos z\ge1-z^2/2$ 与 $(v+w)^2\le2(v^2+w^2)$，损失至多
$$\lambda^2\left(\sum_{x=1}^X \ln^2(X/x)+ XD^2/9\right).$$
因 $s\mapsto\ln^2(1/s)$ 在 $(0,1]$ 上递减，右端点和除以 $X$ 不超过积分 $\int_0^1\ln^2(1/s)\,ds=2$，最后用 $s=e^{-u}$ 后两次分部积分。故 $B=2+D^2/9$ 即可。

若某个固定目标最终有 $F\ge cX$，则 $|\lambda|\le\sqrt{c/(2B)}$ 时最终模长至少 $cX/2$。这个区间可依赖目标。题设可由 [peak-linear-loss](peak_plus.md#peak-linear-loss) 取示性权得到。缺前驱点数等于总正亏损，故至多为 1。将该估计的线性项系数记作 $B_0$。当 $h+1\ge B_0$ 时，线性项至多为 $h(h+1)$。余下有限个 $h$ 用 $2^h$ 界住点数，再统一增大 $C$ 即可，且 $r^{20}<2^{19}$ 保证 $r<2$。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let F : ℕ → ℕ → ℝ := fun t X => (cnt X (fun i => R (i + 1) t) : ℝ); let q : ℕ → ℕ → ℕ := fun h x => ∑ i ∈ Finset.range h, (Tn i x % 2); let angle : ℝ → ℂ := fun a => Complex.exp ((a : ℂ) * Complex.I); let u : ℕ → ℕ → ℕ := fun x t => if h : R x t then Nat.find (show ∃ k : ℕ, Tn k x = t from h) else 0; let J : ℂ → ℂ → ℕ → ℕ → ℂ := fun z w t X => ∑ i ∈ Finset.range X, if R (i + 1) t then z ^ (u (i + 1) t) * w ^ (q (u (i + 1) t) (i + 1)) else 0; (∃ r C : ℝ, 1 < r ∧ r < 2 ∧ 0 < C ∧ ∀ S : Finset ℕ, (∀ x ∈ S, 0 < x) → (S.filter (fun y => ¬ ∃ x ∈ S, T x = y)).card ≤ 1 → ∀ h : ℕ, ((S.filter (fun x => x ≤ 2 ^ h)).card : ℝ) ≤ C * r ^ h + (h : ℝ) * ((h : ℝ) + 1)) → ∃ B : ℝ, 0 < B ∧ ∀ (a : ℝ) (t X : ℕ), 0 < t → F t X - B * a ^ 2 * X ≤ ‖J (angle (a * Real.log 2)) (angle (-(a * Real.log 3))) t X‖)
~~~

</details>
