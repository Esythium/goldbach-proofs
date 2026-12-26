# 无重复轨道在同一高度带的访问次数

[全辑索引](../README.md)

本页列出数学题面和研究提示。折叠的 Lean 部分是需要证明的命题类型。条件定理只证明显式前提下的结论。

- [用奇偶字选出的内部低点控制整段访问数](#band-valley-transfer)　数学推导
- [无重复整数轨道在一个高度带内的访问数能否降到四分之三次幂](#band-simple-visits)　开放问题 · 真值未定

取快捷映射 $T(2v)=v,\ T(2v+1)=3v+2$。从正整数 x 出发，日期从零开始，$x_i=T^ix$。只考察给定的有限段 $0\le i\le n$，要求其中各项两两不同。段后可以入圈，也可以回到该段。访问按日期计，两个端点均可贡献。

第一个问题把计数转到由整段奇偶字选出的内部低点，给出不依赖段长的常数。第二个问题询问访问次数能否满足四分之三次幂上界，目前真值未知。这里的量词允许起点、段长和高度带共同变化。

第一题的上界依赖低点计数常数 $B$。每段分别能选出有限的 $B$，要推出第二题却须给出同时适用的常数。把许多不同段的低点汇总，不能检验这一要求。

## band-valley-transfer

**用奇偶字选出的内部低点控制整段访问数**　数学推导　[L-collatz-band-valley-transfer](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-band-valley-transfer)

正整数上的 T 将偶数减半，奇数 y 送到 (3y+1)/2。取正整数 x、M 和非负整数 n，令 xᵢ=Tⁱx。要求 x₀ 至 xₙ 两两不同，V 数 0≤i≤n 中 M≤xᵢ&lt;2M 的日期。令 Wᵢ 数前 i 个输入 x₀ 至 xᵢ₋₁ 中的奇数，Yᵢ=3^Wᵢ/2ⁱ。选出所有满足下列条件的 0&lt;i&lt;n。xᵢ₋₁ 偶、xᵢ 奇，并且对每个 0≤j≤n 有 512Yᵢ≤(8+|i−j|)³Yⱼ。设非负整数 B 满足，对每个 16ᵏ&lt;2M 的非负整数 k，选中日期里 16ᵏ≤xᵢ&lt;16^(k+1) 的至多 B·8ᵏ 个。证明 V⁴≤(128+160B)⁴M³。

<details><summary>English statement and starting points</summary>

On positive integers T halves even inputs and sends odd y to (3y+1)/2. Take positive integers x,M and a nonnegative integer n. Write xᵢ=Tⁱx. Require x₀ through xₙ to be pairwise distinct and let V count the dates 0≤i≤n with M≤xᵢ&lt;2M. Let Wᵢ count odd terms among x₀ through xᵢ₋₁ and set Yᵢ=3^Wᵢ/2ⁱ. Select exactly those dates 0&lt;i&lt;n for which xᵢ₋₁ is even, xᵢ is odd and 512Yᵢ≤(8+|i−j|)³Yⱼ for every 0≤j≤n. Suppose a nonnegative integer B has the following property. For each integer k≥0 with 16ᵏ&lt;2M, at most B·8ᵏ selected dates have 16ᵏ≤xᵢ&lt;16^(k+1). Prove V⁴≤(128+160B)⁴M³.

For each visit l minimize (8+|l−i|)³Yᵢ over dates i. Check the two-sided condition at a minimizer and use distinctness to control the product correction in both time directions. Keep the assigned height in the allowed layers and account separately for the two endpoints. A counterexample would have to pass every required layer test on the same segment. This reduces the counting problem to selected valleys, whose uniform estimate remains to be proved.

</details>

**如何着手**　给每个来访日 l 选取使 (8+|l−i|)³Yᵢ 最小的日期 i。先检查这个 i 是否满足所列双侧限制，再用无重复性控制从 l 向前或向后比较时的乘积修正。证明必须保证被选中的高度仍在可用层内，并另估首尾两日对总数的影响。若要反驳，应同时核对同一段中所有合格层。这个转移能把全段计数集中到奇偶字限定的低点，留下这些点的统一估计。

**纸面推导**

每个来访日 l 都从 $0,\ldots,n$ 中选一个日期 i，使 $(8+|l-i|)^3Y_i$ 最小。若有多个最小者取最早者。写 $d=|l-i|$。对任一 j 有
$$
(8+d)^3Y_i\le(8+|l-j|)^3Y_j,\qquad
8(8+|l-j|)\le(8+d)(8+|i-j|).
$$
第二式来自三角不等式和展开后的非负交叉项。消去 $(8+d)^3$ 即得 $512Y_i\le(8+|i-j|)^3Y_j$。当 i 为内部日期，若 $x_i$ 偶则 $Y_i/Y_{i+1}=2$，若 $x_{i-1}$ 奇则 $Y_i/Y_{i-1}=3/2$。二者都超过 $729/512$，与相邻日期上的限制矛盾。因此每个内部接收日都被选中，且 $x_{i-1}=2x_i$、$x_{i+1}>x_i$。

还需控制真实高度。写 $x_j=xY_jR_j$，其中 $R_j$ 为前 j 个输入中所有奇数 u 对应的 $1+1/(3u)$ 的乘积，来自逐步代入。若 $i\le l$，则 $R_i/R_l\le 1$。若 $i>l$，其间的 d 个正整数互异，将其从小到大排好，第 r 个至少为 r。故两种情况均有
$$
\frac{R_i}{R_l}\le \prod_{r=1}^d(1+1/(3r))\le d+1,\qquad
\frac{R_i}{R_l}\le\prod_{r=1}^d(1+1/(r+7))^3=((d+8)/8)^3 .
$$
第一式把 $1/(3r)$ 放大到 $1/r$。第二式用 $1/(3r)\le3/(r+7)$ 后再取三次展开的上界。与选取时 j=l 的不等式合用分别给
$$
x_i\le\frac{512(d+1)}{(8+d)^3}x_l\le\frac{512x_l}{(1+d)^2},
\qquad x_i\le x_l<2M.
$$

固定一个接收日 i，由第一界可知 $(1+d)^2<1024M/x_i$。每个非负整数 d 最多有两个对应的 l，因此至多接收 $64\sqrt{M/x_i}$ 个日期。两个端点合计至多 $128\sqrt M$ 个，段长为零时也成立。

取满足 $16^K<2M$ 的最大非负整数 K。内部接收日都在第 0 至 K 层。第 k 层至多有 $B8^k$ 个，每个接收至多 $64\sqrt M/4^k$ 个来访日。合计少于或等于
$$64B\sqrt M\sum_{k=0}^{K}2^k\le128B\sqrt M\,2^K\le160B M^{3/4} ,$$
末步因为 $2^K<(2M)^{1/4}$ 且 $2^{1/4}<5/4$。最后用 $\sqrt M\le M^{3/4}$ 并取四次方。证明覆盖 B 为零及没有内部日期的情形。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun x i => T^[i] x; let S : ℕ → ℕ → Prop := fun x n => ∀ i j : ℕ, i < j → j ≤ n → X x i ≠ X x j; let V : ℕ → ℕ → ℕ → ℕ := fun x n M => ((Finset.range (n+1)).filter (fun i => M ≤ X x i ∧ X x i < 2*M)).card; ∀ x n M B : ℕ, 0 < x → 0 < M → S x n → (let W : ℕ → ℕ := fun i => ((Finset.range i).filter (fun t => X x t % 2 = 1)).card; let G : ℕ → Prop := fun i => 0 < i ∧ i < n ∧ X x (i-1) % 2 = 0 ∧ X x i % 2 = 1 ∧ ∀ j : ℕ, j ≤ n → 512 * 3 ^ (W i) * 2 ^ j ≤ (8 + Nat.dist i j) ^ 3 * 3 ^ (W j) * 2 ^ i; (∀ k : ℕ, 16 ^ k < 2 * M → ((Finset.range (n+1)).filter (fun i => G i ∧ 16 ^ k ≤ X x i ∧ X x i < 16 ^ (k+1))).card ≤ B * 8 ^ k) → V x n M ^ 4 ≤ (128 + 160 * B) ^ 4 * M ^ 3))
~~~

</details>

## band-simple-visits

**无重复整数轨道在一个高度带内的访问数能否降到四分之三次幂**　开放问题 · 真值未定　[L-collatz-band-simple-visits](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-band-simple-visits)

开放问题，真值未知。正整数上的 T 将偶数减半，奇数 y 送到 (3y+1)/2。取正整数 x、M 和非负整数 n，令 xᵢ=Tⁱx。要求 x₀ 至 xₙ 两两不同，V 数 0≤i≤n 中 M≤xᵢ&lt;2M 的日期。是否存在正整数 C，使所有上述 x、n、M 都满足 V≤C·M^(3/4)？轨道可在两次访问之间离开这个区间，日期 n 后允许重复。反例须使同一段内的 V 与 M^(3/4) 之比在一族实例上无界，各实例可取不同起点和长度。

<details><summary>English statement and starting points</summary>

Open problem, truth unknown. On positive integers T halves even inputs and sends odd y to (3y+1)/2. Take positive integers x,M and a nonnegative integer n. Write xᵢ=Tⁱx. Require x₀ through xₙ to be pairwise distinct and let V count the dates 0≤i≤n with M≤xᵢ&lt;2M. Does a positive integer C exist such that V≤C·M^(3/4) for every such x,n,M? The trajectory may leave this interval between visits and repeat after date n. Refutation requires a family with unbounded V/M^(3/4), where each V counts visits on a single segment. Starts and lengths can vary across the family.

Open problem, truth unknown. Existing parity word bounds give an exponent just below 19/20. Use the whole parity word to select interior valleys with an even predecessor and an odd current term, then bound how many can lie on the same orbit segment. The guide constructs more qualifying valleys than the proposed order across separate segments. A uniform constant would sharpen reciprocal sums at large heights and clock errors for merging paths. A refutation must defeat every constant. Fixed lengths or finite samples do not suffice. No deduction of boundedness of positive periodic points from this bound alone is known here.

</details>

**如何着手**　开放问题，真值未知。已有奇偶字估计能把指数降至略低于 19/20。可按整段奇偶字选出前偶后奇的内部低点，再试着限制多少个这样的低点能落在同一条轨道上。导读构造了分散在不同段的真低点，其数量已超过所求量级。若给出统一常数，可改进高位倒数和与两支会合时的误差；反驳须让每个常数都失效。有限样本或固定长度不够，尚无由此单独判定正周期点有界的推导。

**已知切入点与缺口**

**开放问题，真值未知。** 先区分同段计数与跨起点计数。对固定 M，由互异性有 $V\le M$。因此否定本题要让 M 趋于无穷，同时还要让单条有限段中的 $V/M^{3/4}$ 无界。即使每个实例最终都到 1，也可以作为反例族的一员。

**已有的估计。** Garcia 与 Tal 的引理 3 给平移窗口内过多点必在指定步数后碰撞的判据，式 (6) 讨论同步等价类代表集，推论 1 涵盖单轨道的零上 Banach 密度。用引理 3 处理这里的有限段时，可先去掉末尾不足 $\lfloor\log_2 M\rfloor$ 步的日期，再利用相同日数后的末值互异。这给出某个小于 1 的幂和对数因子，未指定本题的指数。Nikzad 等的预印本在引理 2.14 中按二进高度层和奇输入数限制计数，其倒数和结果也没有直接给出这里的逐层幂界。

这里可以重推一个明确基准。令 $P_j$ 计本段内不超过 $2^j$ 的点。对 $j\ge1$，先去掉最后不足 j 步的至多 j 项。余下每个被计点 u 在 j 步内有 w 个奇输入，末点 z 满足
$$2^jz\le3^w(u+2^j-1).$$
逐步归纳即可，奇步把旧截距乘三再加当前的二幂。若 $4\cdot3^w\le2^j$，则 $z\le2^{j-1}$，并且这些末点互异。其余点满足 $(\sqrt3)^w>2^{j/2}/2$。同一奇偶字的两起点之差乘 $3^w/2^j$ 是整数，故在 $1\le u\le2^j$ 中每字至多取一次。按 $(\sqrt3)^w$ 对全部二元字求和给出
$$P_j\le P_{j-1}+j+2\rho^j,\qquad \rho=(1+\sqrt3)/\sqrt2 .$$
由 $P_0\le1$ 且 $\rho>1$ 得 $P_j=O(\rho^j)$，常数与段无关。由 $\sqrt3<17321/10000$ 可检验 $\rho^{20}=(2+\sqrt3)^{10}<2^{19}$。这给 $V=O(M^{\log_2\rho})$，但 $\rho^4=(2+\sqrt3)^2>8$，还达不到四分之三次幂。

**下一步与局限。** 由内部低点转移定理，只要各段被选中的日期在 $[16^k,16^{k+1})$ 内一律不超过 $B8^k$ 即可。反过来若本题成立，把这一区间分成四个两倍高度带，各带贡献至多 $C8^k2^{3j/4}$，其中 $j=0,1,2,3$，故也有这样的 B。仍缺少的是同一段上这批低点的共同限制。

若只检验每个低点各自能否出现在某条真整数段上，候选已经太多。取整数 $m\ge8$，令 $h=4m$，$M=2^h$。考察有 $3m$ 个奇位的长度 h 二元字。奇位记 1，偶位记 $-3$，总和为零。每个字在部分和最小处切开再循环排列，可使所有前缀和非负。每个输出至多对应 h 个输入，故至少有 $\binom{4m}{3m}/(4m)$ 个字的每个非空前缀都含至少四分之三的奇位。

每个这样的字在 $[M,2M)$ 中有唯一的起点 u。上面已证同字的起点模 $2^h$ 相同，这里区间内的整数和全部二元字均有 $2^h$ 个，所以无一遗漏。考虑从 $2u$ 开始先到 u、再按此字走 h 步的段。任一正长度 t 的前缀有 $w\ge3t/4$，因 $3^3>2^4$，故 $3^w/2^t>1$。所以日期 1 的 u 是真实严格最低点，也是band-valley-transfer 中 $Y_i$ 的严格最低点，首个奇位和前置偶位都合格。

这条段确实无重复。否则有一段长度 d 的回返，含 w 个奇输入。每项至少为 M，纯偶步不能回返。乘积式给 $2^d>3^w$，因 $3^2>2^3$ 得 $w<2d/3$。全段 $4m+1$ 个输入中有 $3m$ 个奇数，因此 $3m\le w+4m+1-d$，即 $d<3m+3$。而回返弧的修正 $c=\ln(2^d/3^w)$ 至多为 $d/(3M)$，给出
$$1\le 2^d-3^w=2^d(1-e^{-c})\le2^d c<8(m+1)/2^m<1,$$
矛盾。于是所有这些 u 都通过真实简单段上的低点测试。给奇位概率 $3/4$ 的二项分布在 $3m$ 处取最大值，故
$$\frac{\binom{4m}{3m}}{4m}\ge\frac{(256/27)^m}{4m(4m+1)} .$$
这比 $M^{3/4}=8^m$ 大无界倍，但使用了不同的段，不能反驳本题。

**若上界成立。** 当整段各项均不低于正整数 H 时，在 $[2^j H,2^{j+1}H)$ 内每项倒数至多为 $1/(2^jH)$。逐层相加得
$$\sum_{i=0}^n1/x_i\le C H^{-1/4}/(1-2^{-1/4}).$$
因此若两条这样的段从 x、y 分别走 i、j 步抵达同一末点，奇输入数为 a、b，段内高度下界分别为 H、K，令 $D=C/(3(1-2^{-1/4}))$，逐步乘积取对数并相减得到
$$-D K^{-1/4}\le(i-j)\ln2-(a-b)\ln3-\ln(x/y)\le D H^{-1/4}.$$
这里只用每个奇输入 u 给出的修正在 0 和 $1/(3u)$ 之间。对最短周期只取一周输入，省去最后重复的终点，则得到随最低点增大而趋零的对数修正。周期越长，两整数幂的对数差也可能很小，仍缺少排除所有长周期的估计。

相关文献包括 [Garcia 与 Tal，Acta Arithmetica 90 (1999)，引理 3、式 (6) 和推论 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa90/aa9033.pdf#page=4)，以及 [Nikzad、Frinkle 与 Bagherzadeh，Hexagon 2611.00033，v1，引理 2.14](https://hexagonmath.org/pdf/2611.00033#page=21)。本辑另见 [peak-linear-loss](peak_plus.md#peak-linear-loss) 的有限段计数和 [escape-high-error](escape_extra.md#escape-high-error) 的会合误差。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun x i => T^[i] x; let S : ℕ → ℕ → Prop := fun x n => ∀ i j : ℕ, i < j → j ≤ n → X x i ≠ X x j; let V : ℕ → ℕ → ℕ → ℕ := fun x n M => ((Finset.range (n+1)).filter (fun i => M ≤ X x i ∧ X x i < 2*M)).card; ∃ C : ℕ, 0 < C ∧ ∀ x n M : ℕ, 0 < x → 0 < M → S x n → V x n M ^ 4 ≤ C ^ 4 * M ^ 3)
~~~

</details>
