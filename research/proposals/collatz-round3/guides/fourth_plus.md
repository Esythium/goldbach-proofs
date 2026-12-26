# 真实截断路径与四次矩模型的边界

[全辑索引](../README.md) · [从首入奇偶字的四角计数到周期点有界](fourth.md)

本页列出数学题面和研究提示。折叠的 Lean 部分是需要证明的命题类型。条件定理只证明显式前提下的结论。

- [线性时长下单一末点的标签碰撞指数衰减](#fourth-short-fibre)　数学推导
- [固定实际末点的多切口联合碰撞极限](#fourth-cut-chain)　数学推导
- [允许末点改变的交换成功率与三进平移交叠](#fourth-uncoloured-corners)　数学推导
- [不固定末点的首入交换判据](#fourth-cap-collapse)　等价定理
- [四路等和钟差可逼近任何有限自相关混合](#fourth-clock-realisation)　数学推导
- [可逼近的钟差律在有限标签下的误差下界](#fourth-finite-label-cost)　数学推导
- [最大指数谱增长同时容许绝对连续律与无原子奇异律](#fourth-full-spectrum)　数学推导

$T(2a)=a$，$T(2a+1)=3a+2$，$U_t=T^t$，$I_t=[2^t,2^{t+1})\cap\mathbb N$。记 $K_t$ 为前 $t$ 个输入的奇数个数，称为奇重，$J_t(x)=(K_t(x),U_t(x\bmod 2^t))$。集合 $U_i^\times$ 指模 $3^i$ 的单位，大小 $q_i=2\cdot3^{i-1}$，$i\ge1$。另设 $q_0=1$。下文把有序对取样理解为独立有放回取样。真实路径部分在整数轨道上研究切口的联合分布。后面的抽样与相容表只检验概率模型，不假定来自真实轨道。

### 真实奇偶字与逆间距

设 $K_t$ 数前 $t$ 个输入中的奇数，$U_t=T^t$。先列出基本事实。

1. 相同的 $t$ 位奇偶字迫使起点模 $2^t$ 同余。由末态模 1 同余逐步倒推，每一步把同余模数乘 2，遇到奇步再消去可逆的 3。反过来起点差是 $2^t a$ 时前 $t$ 步同字，末态差为 $3^{K_t}a$，逐步代入即得。所以任一段 $2^t$ 个连续非负整数与所有长 $t$ 的奇偶字双射。
2. 若 $b<2^t$，则 $U_tb<3^{K_t(b)}$。对 $t$ 归纳，从 $t$ 到 $t+1$ 时用平移公式先得 $U_t b<2\cdot3^{K_t(b)}$。偶数折半，奇数至多为 $2\cdot3^{K_t(b)}-1$，故下一步满足所求。于是 $x\in I_t$、奇重 $k$ 时 $3^k\le U_tx<2\cdot3^k$。若 $k>0$，最后的奇步给出模 3 的单位，后续折半保持它，左端严格。若 $k=0$ 则为 1。各带不交。

 从单位末点 $v$ 向前追溯一次奇输入，使用 $v\mapsto (2^b v-1)/3$，$b\ge1$。若更早还有奇输入，必须令 $2^b v\bmod9\in\{4,7\}$。每 6 个连续位置中有 2 个可选，按每组六个从 1 开始排序，两个位置分别落在 $[1,4],[3,6]$。把每个可选位置依次对应三个普通正整数 $a$，即第 $s$ 个对应 $3s-2,3s-1,3s$，恒有 $|a-b|\le3$。若是整段最早的奇输入，允许所得数是 3 的倍数，只需 $2^b v\equiv1\bmod3$，此时每个允许位置对应两个普通正整数且 $|a-b|\le1$。每步从当前 $v$ 重算排序，给定普通间距就唯一确定原间距。倒读的总间距不足段长时在最早端补偶步。不同实际奇偶字对应不交的普通间距串。

设一段长 $s$、含 $l\ge1$ 个奇输入，要求末点 $z$ 位于相应开带且为单位。数这样的带内起点为 $N_s(z)$。每份实际历史对应 $q_l$ 份普通串，普通正间距的部分和是递增位置，故
$$
 \binom{\max(0,s-3l)}l\ \le\ q_l N_s(z)\ \le\ \binom{s+3l}l. \tag{1}
$$
左式是从总预算不超过 $s-3l$ 的普通串反向构造，末点所属带保证起点落在所需区间。

这些约定沿用[首入表与回返时刻](https://github.com/Esythium/goldbach-proofs/blob/7c9445915fd4044de47845618328794ee011cdc7/research/proposals/collatz-recurrence/routes/return.md)的起点区间。把一个长 $s$ 的奇偶字中奇输入的时刻写为 $0\le p_1<\cdots<p_a<s$，它的仿射式是
$$
 2^s T^s x=3^a x+B,\qquad B=\sum_{j=1}^a 2^{p_j}3^{a-j}.
$$
因此 $0\le B<2^s3^a$。给定 $a,B$，字可由起点模 $2^s$ 的唯一余类恢复。下面还会用到 2 在模 $3^a$ 的单位群中阶为 $q_a$ 的事实。由 $4=1+3$ 连续立方即得 $v_3(4^{3^t}-1)=t+1$，再取与 3 互素的次幂不改变赋值。奇指数由模 3 排除，故阶如上。

## fourth-short-fibre

**线性时长下单一末点的标签碰撞指数衰减**　数学推导　[L-collatz-fourth-short-fibre](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-fourth-short-fibre)

快捷映射 T 偶数减半，奇数 x 送到 (3x+1)/2。Jₙ(x) 的两项为前 n 个输入中奇数的个数与 Tⁿ(x mod 2ⁿ)，从时刻 0 起，取最小非负余数。令 n=20k。对整数 3ᵏ&lt;y&lt;2·3ᵏ，3 不整除 y，记 A 为区间 [2^(2n),2^(2n+1)) 内在第 2n 步到达 y 的整数起点数，E 为其中 Jₙ 相同的有序起点对数，计入对角线。证明存在实数 c&gt;0 和正整数 k₀，使所有整数 k≥k₀ 和每个这样的 y 同时满足 A&gt;0 与 E≤exp(−ck)A²。

<details><summary>English statement and starting points</summary>

The shortcut map T halves even inputs and sends odd x to (3x+1)/2. Write Jₙ(x) for the pair consisting of the number of odd inputs at times 0 through n−1 and Tⁿ(x mod 2ⁿ), using the least nonnegative remainder. Set n=20k. For an integer y strictly between 3ᵏ and 2·3ᵏ with 3 not dividing y, let A count integer starts in [2^(2n),2^(2n+1)) reaching y at step 2n. Let E count ordered pairs of these starts having equal Jₙ, including identical pairs. Prove that some real c&gt;0 and positive integer k₀ give A&gt;0 and E≤exp(−ck)A² for every integer k≥k₀ and every such y.

Using only the residue of the last odd position leaves a constant k/n error. Order the legal backward gaps and try correcting their rounding errors by a function of the current state modulo 9. For i odd inputs before the cut, fix the suffix starting ⌊3i/2⌋ steps past the cut and compare all possible prefixes with those of one label. A positive exponent must work for every endpoint and include small i. This tests dispersion at one endpoint on a linear time scale. A return filter over many endpoints requires separate work.

</details>

**如何着手**　只用最后一个奇位置的余类，误差项 k/n 在这里是常数。可从后往前排列合法奇步间距，用模 9 的状态修正普通间距与合法间距之间的误差。对切口前有 i 个奇输入的路径，试固定切口后第 ⌊3i/2⌋ 步起的余字，比较整个组与指定标签的可选前段数。交付须对每个末点有统一正指数，同时覆盖小 i。它检验真实单末点在短时长能否分散，全表的回返筛选仍需单独分析。

**纸面推导**

先证一条线性步数范围的估计。令 $N_s(z)$ 为 $I_s$ 中走 $s$ 步到 $z$ 的起点数，其中 $z$ 是 $3^d<z<2\cdot3^d$ 的单位。对实数 $u>d>0$ 写
$$
 F(d,u)=u\log u-(u-d)\log(u-d)-d\log d .
$$
对所有充分大的 $d$ 和 $20d\le s\le500d$，一致地有
$$
 \exp F(d,s-0.73d)\ \le\ q_d N_s(z)\ \le\ \exp F(d,s+0.73d). \tag{2}
$$
这一步取代前言 (1) 的每步正负 3。它只比较指数，未断言计数的相对误差趋于零。

**给逆间距的误差加一项校正。** 从 $v=z$ 出发，按前言将独立的普通正间距 $a$ 逐步改为实际间距 $b$，更新 $v'=(2^b v-1)/3$。每一步的 $b$ 按更新前的 $v$ 确定。除末次外，$v\bmod9=1,2,4,5,7,8$ 对应的首两可用位置分别为
$$
 (2,4),\ (1,3),\ (2,6),\ (3,5),\ (4,6),\ (1,5),
$$
重复周期为 6。令 $h(v)$ 为相应位置的均值减 $7/2$。设
$$D=b-a-h(v)+h(v').$$
在末次直接置 $D=0$。因为 $|h|\le3/2$ 且末次 $|b-a|\le1$，沿任一路径都有
$$
 \left|\sum b-\sum a-\sum D\right|\le4.
$$

给定更新前的 $v$，非末次的 $D$ 是 $a$ 模 18 的函数。记 $E_0$ 为 1 至 18 上的均匀平均，则
$$
 |D|\le3,\quad E_0D=0,\quad E_0D^2=7/3. \tag{3}
$$
验证如下。对固定六元块的前后三个位置，$b-a-h(v)$ 各有三个连续值，两组三元组的中心互为相反数，绝对值 $1/2$。故全块均值为零，平方均值为 $2/3+1/4=11/12$。六个可取的 $b$ 模 18 使 $2^bv\bmod27$ 取遍形如 $1+3w$ 的六个余类，其中 $w$ 取遍模 9 单位。每个 $b$ 各配三个 $a$，故 $h(v')$ 平均为零，平方均值亦为 $11/12$。为检查交叉项，注意同一六元块中第一可用位置对应的更新状态模 3 固定，三块间其模 9 余类各异。第二可用位置给另一模 3 类。若两位置差为 2，则第一位置给 $2^b v\equiv4\bmod9$，第二给 7，三元中心分别为 $1/2,-1/2$。差为 4 时两列与中心符号都反过来。$h$ 在 $1,4,7$ 的平均为 $1/2$，在 $2,5,8$ 的平均为 $-1/2$，故交叉期望为 $1/4$。相加得 (3)。

**倾斜后的误差。** 改令 $a$ 的概率为 $e^{-\lambda a}/M(\lambda)$，其中 $M(\lambda)=1/(e^\lambda-1)$，$0<\lambda\le0.054$。模 18 概率正比于 $e^{-\lambda x}$，$x=a-9.5$ 在首个周期中取值。因 $E_0x=0$，归一因子 $E_0e^{-\lambda x}\ge1$。用 $E_0 x^2<27$、$|x|\le8.5$、$e^{8.5\lambda}<1.6$ 及带二次余项的 Taylor 式，
$$
 |E_\lambda D|\le\lambda \sqrt{27\cdot7/3}(1+4.25\lambda\cdot1.6)<0.60 .
$$
这里用 $E_0D=0$ 消去常数项，再以 Cauchy 控制 $E_0|xD|$。又由 $E_\lambda D^2\le e^{8.5\lambda}(7/3)$ 和 $e^{11.5\lambda}<1.9$ 得
$$
 E_\lambda e^{-\lambda D}\le 1+0.60\lambda+\tfrac76\lambda^2\cdot1.9\le e^{0.72\lambda}.
$$
这些界在给定全部过去后成立，末次 $D=0$ 也满足。所用两个指数数值界可由 $e^t\le1+t+t^2/(2(1-t/3))$ 在 $0\le t<3$ 上验证。

**由普通串计数。** $q_d N_s(z)$ 恰为满足实际总间距 $\sum b\le s$ 的普通串数。对 $u>d$ 令 $\lambda=\log(u/(u-d))$，则 $d\log M(\lambda)+\lambda u=F(d,u)$。以下两个 $u$ 都有 $19.3d\le u\le501d$，故 $1/501\le\lambda\le0.054$。

取 $u=s+0.73d$，逐步取条件平均，
$$
 q_d N_s(z)\le e^{\lambda s}\sum_{\text{普通串}}e^{-\lambda\sum b}
 \le M(\lambda)^d e^{\lambda(s+4+0.72d)}.
$$
$d\ge400$ 时给出 (2) 的上界。取 $u=s-0.70d$，此时 $\sum a$ 的均值为 $u$，方差为 $O(d)$，常数对所取参数一致。把 $D$ 各自减去给定过去的条件均值，所得各项两两正交，故和的方差也为 $O(d)$。由 Chebyshev，对所有充分大的 $d$，以下两条以至少 $1/2$ 的概率共同成立，
$$
 |\sum a-u|\le d^{2/3},\qquad \sum D\le0.60d+d^{2/3}.
$$
此时 $\sum b\le s-0.10d+2d^{2/3}+4\le s$。每个这种普通串概率至多 $M(\lambda)^{-d}e^{-\lambda(u-d^{2/3})}$，故总数至少 $\tfrac12 e^{F(d,u)-\lambda d^{2/3}}$。因 $\partial_u F=\log(u/(u-d))$ 随 $u$ 递减，从 $u$ 减去 $0.03d$ 所损失的 $F$ 至少为 $0.03d\lambda$，足以吸收前述误差，证毕 (2)。

**先处理切口之前奇输入稀少的情况。** 在题设 $n=20k$ 下，$q_k A\ge\binom{2n-3k}k>0$。若前半奇重为 $i$，则倒读实际间距恰有 $k-i$ 个部分和不超过 $n$。由于对应的普通部分和误差至多 $3k$，首批普通部分和不超过 $n+3k$，余下 $i$ 个在 $(n-3k,2n+3k]$。忽略两组的交错限制，前半奇重为 $i$ 的比例至多
$$
 \frac{\binom{n+3k}{k-i}\binom{n+6k}i}{\binom{2n-3k}k}
 \le\binom ki(26/36)^k .
$$
当 $0\le i<k/20$，$\binom ki\le(20e)^{k/20}$，这是因为 $i>0$ 时有 $(ek/i)^i$ 上界且它在此范围递增，$i=0$ 时直接成立。于是这一层任一标签的比例指数衰减，因 $(20e)^{1/20}\cdot26/36<1$。

**较大奇重强迫一段字唯一。** 固定 $i\ge k/20$ 与标签第二项 $u$。取 $\ell=\lfloor3i/2\rfloor$，按时刻 $n+\ell$ 至 $2n-1$ 的奇偶字分组。只考虑出现所给标签的组。给定后段字和末点 $y$，逐步倒推确定时刻 $n+\ell$ 的值 $v$。前 $n+\ell$ 步的奇重 $d$ 为 $k$ 减去后段奇重，且 $i\le d\le k$。记 $r=d-i$。

此组的总数正是 $N_{n+\ell}(3^d+(v\bmod3^d))$。为见此，设 $b$ 为前段字在 $[0,2^{n+\ell})$ 的唯一代表。时刻 $n+\ell$ 的值为 $3^d\lfloor x/2^{n+\ell}\rfloor+T^{n+\ell}b$，第二项小于 $3^d$，故第二项由 $v$ 模 $3^d$ 的余数确定。第一项的商固定且在 $I_{n-\ell}$ 内，由组非空可知。每个具有该余数和奇重的前段字配上这个商均给出一个合格起点。特别地，$v$ 自身无需落在标准带内。

令 $w=T^n x$。长度 $\ell$ 的中间字有 $r$ 个奇输入，满足
$$
 2^\ell v=3^r w+B,\qquad  B\equiv2^\ell v-3^ru\pmod{3^d}.
$$
因 $0\le B<2^\ell3^r<3^d$，$B$ 唯一，$w$ 也唯一。与上一段同理，该标签在组中的人数至多 $N_n(3^i+u)$。两个标准带末点都为单位。式 (2) 适用，因为 $n/i\le400$，$20\le(n+\ell)/d\le402$，且 $i,d$ 一起趋于无穷。于是组内该标签占比至多
$$
 3^{d-i}\exp\{F(i,n+0.73i)-F(d,n+\ell-0.73d)\}.
$$
在 $i\le t\le d$ 上置 $S=n+\ell-0.73t$。函数 $F(t,S)$ 对 $t$ 的全导数为 $\log((S-t)/t)-0.73\log(S/(S-t))>\log3$，由 $S/t\ge19.27$ 即得。故可把上界中的 $d$ 降到 $i$，同时去掉 $3^{d-i}$。此时第二个 $F$ 的第二自变量比第一个大至少 $0.04i-1$，在两点间 $\partial_uF(i,u)\ge i/u\ge1/402$。所以对足够大的 $k$ 该比例至多 $e^{-k/402000}$。没有出现该标签的组占比为零，合并各组得到同一上界。

每个标签的质量均至多 $e^{-ck}$，其中 $c>0$ 取两种情形都适用的常数。各质量之和为 1，故其平方和 $E/A^2$ 也至多 $e^{-ck}$。这只控制指定末点的条件分布，不提供真实首入筛选的统一碰撞下界。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let U : ℕ → ℕ → ℕ := fun n x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) n; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let K : ℕ → ℕ → ℕ := fun n x => ((Finset.range n).filter (fun t => U t x % 2 = 1)).card; let J : ℕ → ℕ → ℕ × ℕ := fun n x => (K n x, U n (x % (2 ^ n))); ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k y : ℕ, k₀ ≤ k → 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 → let n := 20 * k; let S := (I (2 * n)).filter (fun x => U (2 * n) x = y); let E := ((S ×ˢ S).filter (fun w => J n w.1 = J n w.2)).card; 0 < S.card ∧ (E : ℝ) ≤ Real.exp (-(c * (k : ℝ))) * (S.card : ℝ) ^ 2)
~~~

</details>

## fourth-cut-chain

**固定实际末点的多切口联合碰撞极限**　数学推导　[L-collatz-fourth-cut-chain](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-fourth-cut-chain)

快捷映射 T 偶数减半，奇数 x 送到 (3x+1)/2。Jₙ(x) 的两项为前 n 个输入中奇数的个数与 Tⁿ(x mod 2ⁿ)，从时刻 0 起，取最小非负余数。固定整数 b≥3、k≥1 和 3ᵏ&lt;y&lt;2·3ᵏ，3 不整除 y。从 [2^(bn),2^(bn+1)) 中第 bn 步到 y 的整数起点独立均匀抽两次。证明充分大 n 时可抽，且所有 1≤h&lt;b 处 Jₕₙ 都相同的概率趋于 ∑ₐ[k!/(bᵏ∏aⱼ!)]²∏\_{j&lt;t,aⱼ&gt;0}1/q\_{sⱼ}。和遍历 b 个非负整数 a₁,…,a\_b 之和为 k 的所有分配，sⱼ 为前 j 项的和，t 为末个正项位置，qₛ=2·3^(s−1) 用于 s&gt;0。

<details><summary>English statement and starting points</summary>

The shortcut map T halves even inputs and sends odd x to (3x+1)/2. Write Jₙ(x) for the pair consisting of the number of odd inputs at times 0 through n−1 and Tⁿ(x mod 2ⁿ), using the least nonnegative remainder. Fix integers b≥3, k≥1 and 3ᵏ&lt;y&lt;2·3ᵏ with 3 not dividing y. Draw two independent uniform starts among the integers in [2^(bn),2^(bn+1)) going to y after bn steps. Prove eventual nonemptiness and convergence of the probability that all J\_{hn} match for 1≤h&lt;b to ∑ₐ[k!/(bᵏ∏aⱼ!)]²∏\_{j&lt;t,aⱼ&gt;0}1/q\_{sⱼ}. Sum over b nonnegative integers a₁,…,a\_b totaling k. Write sⱼ for the sum through j, t for the last positive index and qₛ=2·3^(s−1) for s&gt;0.

Each parity word has a unique representative in the starting interval. Fix the odd counts of the blocks and solve for the last odd position of one nonempty block, including the previous blocks in the modulus. The endpoint pins one apparently free label. The joint limit must include runs of empty blocks and the case of an all-even final block. It tests multiplication of single-cut probabilities. The fixed-k conclusion gives no uniform bound when k grows with n. Distinguish each block count from its cumulative count.

</details>

**如何着手**　奇偶字在给定起点区间各有一个代表。先固定各块的奇输入数，解一个非空块的最后一个奇位置，对应模数要计入此前所有块。末点 y 会再确定一个看似可选的标签。目标是联合概率的完整极限，需处理相邻空块和最后一块全偶的情况。它能检验按切口独立相乘的简化是否可行。固定 k 的极限未控制 k 随 n 一起增长。尤其要区分块内奇重与累计奇重。

**纸面推导**

**一块的条件计数。** 前面已有 $l$ 个奇输入，已知当前值模 $3^l$ 的余数 $u$。后接长 $n$、有 $a\ge1$ 个奇输入的块后，累计奇重 $s=l+a$，新标签的第二项是新状态模 $3^s$ 的余数。由前言仿射式，要指定此余数为单位 $v$，条件恰为
$$
 2^n v\equiv 3^a u+\sum_{j=1}^a2^{p_j}3^{a-j}\pmod {3^s}.
$$
固定头 $a-1$ 个位置后，$2^{p_a}$ 被指定为一个单位，故 $p_a$ 在余下区间中恰限于一类模 $q_s$ 的整数。允许位置数是区间长度除以 $q_s$，绝对误差至多 1。对头 $a-1$ 个位置求和，得到
$$
 \frac{\binom na}{q_s}+O\left(\binom n{a-1}\right).
$$
误差与 $u,v$ 无关，$a=1$ 时也成立。$a=0$ 时没有自由位置，余数在旧模数下乘 $2^{-n}$，这是双射。奇重为零时只有余数 0。

**按块指定全部标签。** 固定 $a_1,\ldots,a_b$ 和为 $k$，设 $s_j=\sum_{i\le j}a_i$，$t$ 是最后非空块。给所有 $j<t$ 的非空块独立指定一个累计单位余数。最后非空块的余数由 $y$ 倒过末尾的全偶块唯一确定。总奇重和末余数固定便确定了实际末点，因为它处于相应的标准带。任意所选的整字在 $I_{bn}$ 都有唯一代表。故每套余数的字数为
$$
 (1+O_{k,b}(1/n))\prod_{j:a_j>0}\frac{\binom n{a_j}}{q_{s_j}}.
$$
这一步直接把逐块计数相乘，每步只读上步的余数。单块结果还给出所有合格字数为 $(1+O_k(1/n))\binom{bn}k/q_k$，故充分大时非空。将两式相除，每套余数的概率趋于
$$
 \frac{k!}{b^k\prod_j a_j!}\prod_{j<t,\ a_j>0}q_{s_j}^{-1}.
$$
一对合格路径在每个内部切口标签相等，当且仅当它们在同一分配和同一套自由余数中。事实上各切口累计奇重连同总奇重给出全部块奇重，空块只传递旧值，末块余数已定。每个分配有 $\prod_{j<t,a_j>0}q_{s_j}$ 套自由余数。按上述有限分类求概率的平方和，就得到题式。即使末尾有空块，受末点约束的也只是最后一个非空块。

**两段推论。** 论证同样覆盖 $b=2$。设 $i=a_1$，$a_2=k-i$，则极限为
$$
 4^{-k}\left(1+\sum_{i=0}^{k-1}\binom ki^2/q_i\right).
$$
当 $i=k$ 时，第一段就是最后的非空块，所以单列的 1 没有再除以 $q_k$。例如 $k=1$ 时极限是 $1/2$。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let U : ℕ → ℕ → ℕ := fun n x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) n; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let K : ℕ → ℕ → ℕ := fun n x => ((Finset.range n).filter (fun t => U t x % 2 = 1)).card; let J : ℕ → ℕ → ℕ × ℕ := fun n x => (K n x, U n (x % (2 ^ n))); let q : ℕ → ℝ := fun s => if s = 0 then 1 else 2 * (3 : ℝ) ^ (s - 1);
∀ b k y : ℕ, 3 ≤ b → 1 ≤ k → 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 →
  let S : ℕ → Finset ℕ := fun n => (I (b*n)).filter (fun x => U (b*n) x = y)
  let R : ℕ → ℝ := fun n => (((S n ×ˢ S n).filter (fun p => ∀ h : ℕ, 1 ≤ h → h < b → J (h*n) p.1 = J (h*n) p.2)).card : ℝ) / ((S n).card : ℝ)^2
  let A := (Finset.univ : Finset (Fin b → Fin (k+1))).filter (fun a => (∑ j, (a j).val) = k)
  let V : ℝ := ∑ a ∈ A, ((Nat.factorial k : ℝ) / ((b : ℝ)^k * ∏ j, (Nat.factorial (a j).val : ℝ)))^2 *
    ∏ j : Fin b, if 0 < (a j).val ∧ (∃ l : Fin b, j < l ∧ 0 < (a l).val) then
      (q (∑ l : Fin b, if l ≤ j then (a l).val else 0))⁻¹ else 1
  (∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < (S n).card) ∧ Filter.Tendsto R Filter.atTop (nhds V))
~~~

</details>

## fourth-uncoloured-corners

**允许末点改变的交换成功率与三进平移交叠**　数学推导　[L-collatz-fourth-uncoloured-corners](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-fourth-uncoloured-corners)

快捷映射 T 偶数减半，奇数 x 送到 (3x+1)/2。对两个入选起点，交换它们前 n 步输入奇偶字，后 n 步的字各自保留，两份拼接字均在 I₂ₙ=[2^(2n),2^(2n+1)) 的整数中取代表。固定整数 k≥2，取非空集合 Y，成员为模 3ᵏ 的单位。入选条件是在 I₂ₙ 中，前 2n 步有 k 个奇输入，且第 2n 步末点模 3ᵏ 属于 Y。证明充分大 n 时可独立均匀抽两次，两份新字都入选的概率趋于 4^(−k)[2+∑\_{i=1}^{k−1} C(k,i)² E[(|Y∩(Y+3^(k−i)(a−b))|/|Y|)²]]。C 是二项式系数，E 对括号内比值的平方取期望，a,b 独立均匀取模 3ⁱ 单位。末点可改变。

<details><summary>English statement and starting points</summary>

The shortcut map T halves even inputs and sends odd x to (3x+1)/2. For a pair of selected starts, interchange the first n input parities as blocks, keeping each last n-parity block in place. Represent each new word by the unique integer in I₂ₙ=[2^(2n),2^(2n+1)). Fix k≥2 and a nonempty subset Y of the units modulo 3ᵏ. Select starts in I₂ₙ with k odd inputs among the first 2n and endpoint at step 2n in Y modulo 3ᵏ. Prove eventual nonemptiness and convergence of the probability for two independent uniform draws that both new words pass to 4^(−k)[2+∑\_{i=1}^{k−1} C(k,i)² E[(|Y∩(Y+3^(k−i)(a−b))|/|Y|)²]]. Here C denotes a binomial coefficient and a,b are independent uniform units modulo 3ⁱ. The endpoints may change.

View the two halves of a word as the row and column of a table. Fix two rows and count their common acceptable columns, applying the endpoint test at the full modulus. Two independent choices of columns determine where the square belongs. Explain how the n-dependent unit factor disappears and handle empty halves. Compare singletons with the full unit set. The fixed-weight calculation gives no uniform lower bound for growing first-entry tables. Count each cell only once.

</details>

**如何着手**　长 2n 的字形成一张以前后两半为行列的表。先固定两行，数与它们同时相容的列，注意末点筛选在完整模数上施加。期望中平方的位置由两次独立选列决定。完整答案需解释随 n 改变的单位因子如何消去，并核对空半段。取单点与全部单位可检验哪些增量来自允许末点更换。结论限于固定奇重，不给增长中首入表的一致下界。表中同一格只按一次计。

**纸面推导**

总奇重仍须为 $k$，故两条路径的前半奇重必须相同，记为 $i$。反之若相同，交换后两条路径的总奇重不变，还需核查末点余数。

固定 $0<i<k$，令 $j=k-i$。每个前半字给一行，设其切口余数为 $a\in U_i^\times$，每个后半字给一列。列的仿射常数除以 $2^n$ 后在模 $3^k$ 意义下记为 $c$。整字末余数是
$$
 c+3^j2^{-n}a\pmod{3^k}.
$$
由上一节单块计数，余数为 $a$ 的行数为 $\binom ni/q_i+O_k(n^{i-1})$。对列也固定末个奇位置之前的所有奇位置，并直接在模 $3^k$ 下解最后一项。每个单位 $c$ 的列数为 $\binom nj/q_k+O_k(n^{j-1})$。列计数模数取总奇重 $k$。

一行中入选列的 $c$ 集合为 $Y-3^j2^{-n}a$，因 $j>0$ 全为单位。行 $a,b$ 的共用列数除以单行入选列数即为
$$
 \frac{|Y\cap(Y+3^j2^{-n}(a-b))|}{|Y|}+O_k(1/n).
$$
给定这一对行，成功需要两份列都属于共用列集合，条件概率是上式主项的平方加 $O_k(1/n)$。在该层中，入选起点的行余数均趋于均匀，且两次抽样独立。乘 $2^{-n}$ 是 $U_i^\times$ 的一个置换，故取平均后 $n$ 从主项中消失。

由单块计数或上面行列相乘，内部层入选总数为 $\binom ni\binom nj|Y|/q_k+O_k(n^{k-1})$。两端层 $i=0,k$ 只有一个全偶半段，两词交换后保留原词或互换整词，成功率为 1。两端层分别有 $\binom nk|Y|/q_k+O_k(n^{k-1})$ 个起点。总数为 $\binom{2n}k|Y|/q_k+O_k(n^{k-1})$，最终为正。每层概率的极限为 $2^{-k}\binom ki$。把各层概率平方乘条件成功率再相加即证题式。

取全部单位时，各交叠比例为 1，所得极限是 $4^{-k}\binom{2k}k$。取单点时，内部层交叠只有 $a=b$ 才非空，退化到两段单末点公式。两者对同一奇重层的差异来自交换后是否允许更换末点。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let U : ℕ → ℕ → ℕ := fun n x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) n; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let K : ℕ → ℕ → ℕ := fun n x => ((Finset.range n).filter (fun t => U t x % 2 = 1)).card; let J : ℕ → ℕ → ℕ × ℕ := fun n x => (K n x, U n (x % (2 ^ n))); let Mix : ℕ → ℕ → ℕ → ℕ → Prop := fun n x y z =>
  (∀ j : ℕ, j < n → U j z % 2 = U j x % 2) ∧
  (∀ j : ℕ, j < n → U (n+j) z % 2 = U (n+j) y % 2)
let E : ℕ → Finset ℕ → ℕ := fun n S =>
  ((S ×ˢ S).filter (fun p => (∃ z ∈ S, Mix n p.1 p.2 z) ∧ (∃ z ∈ S, Mix n p.2 p.1 z))).card
let V : ℕ → Finset ℕ := fun i => (Finset.range (3 ^ i)).filter (fun a => a % 3 ≠ 0)
∀ (k : ℕ) (Y : Finset ℕ), 2 ≤ k → Y.Nonempty → Y ⊆ V k →
  let S : ℕ → Finset ℕ := fun n => (I (2*n)).filter (fun x => K (2*n) x = k ∧ U (2*n) x % (3 ^ k) ∈ Y)
  let G : ℕ → ℕ → ℕ → ℝ := fun i a b =>
    (((Y.filter (fun y => (y + 3 ^ (k-i) * (a + 3 ^ i - b)) % (3 ^ k) ∈ Y)).card : ℝ) / (Y.card : ℝ))^2
  let F : ℝ := (2 + ∑ i ∈ Finset.Ico 1 k, (Nat.choose k i : ℝ)^2 *
    (∑ a ∈ V i, ∑ b ∈ V i, G i a b) / ((V i).card : ℝ)^2) / (4 : ℝ)^k
  (∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < (S n).card) ∧ Filter.Tendsto (fun n => (E n (S n) : ℝ) / ((S n).card : ℝ)^2) Filter.atTop (nhds F))
~~~

</details>

## fourth-cap-collapse

**不固定末点的首入交换判据**　等价定理　[L-collatz-fourth-cap-collapse](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-fourth-cap-collapse)

快捷映射 T 偶数减半，奇数 x 送到 (3x+1)/2。对两个入选起点，交换它们前 n 步输入奇偶字，后 n 步的字各自保留，两份拼接字均在 I₂ₙ=[2^(2n),2^(2n+1)) 的整数中取代表。令 Pᵣ 包含恰好那些能在 1 至 r 步内回返的正整数。入选条件是在 I₂ₙ 中，第 2n+2 步在 Pᵣ 而第 2n+1 步不在其中。令 A 数入选起点，E 数两份拼接字也都入选的入选有序对，允许重复。证明全体正周期点有界当且仅当有常数 c&gt;0，对每个整数 r≥1 和 N≥0，存在整数 n≥N 使 E≥cA²。空表自动通过。

<details><summary>English statement and starting points</summary>

The shortcut map T halves even inputs and sends odd x to (3x+1)/2. For a pair of selected starts, interchange the first n input parities as blocks, keeping each last n-parity block in place. Represent each new word by the unique integer in I₂ₙ=[2^(2n),2^(2n+1)). Let Pᵣ consist of the positive integers returning to themselves in 1 to r steps. Select starts in I₂ₙ that are in Pᵣ at step 2n+2 and outside at step 2n+1. Let A count selected starts and E ordered pairs of them, including equal pairs, for which both new words pass. Prove that all positive periodic points are bounded if and only if there exists c&gt;0 such that for every integer r≥1 and N≥0 some integer n≥N has E≥cA². Empty tables pass.

Matching cut labels suffice to keep both endpoints. For the converse allow new endpoints, first fixing r and finding accepted words of maximum odd count. The sum of the odd counts of the pair survives the swap. Include empty tables and give the order of quantifiers for the constant. The equivalence leaves the uniform success rate and escape open. A single endpoint with enough preimages at the top polynomial degree suffices to make the lower layers negligible.

</details>

**如何着手**　已知相同切口标签足以让两条新路径保留原末点。反向要允许它们改换末点，可先固定 r 找到最高奇重的入选路径，再用两条字的总奇输入数之和不变。须处理 r 较小时的空表及统一常数的量词。等价式本身未给出所需成功率，也未排除逃逸。可用某一固定末点的逆像已经有最高次幂数量，来排除所有低奇重路径占有正比例的情形。

**纸面推导**

若全体周期点不超过 $M$，入选路径第 $2n$ 步的值 $y$ 至多为 $4M$，故总奇重小于满足 $3^D>4M$ 的常数 $D$。切口标签至多 $1+\sum_{i=1}^D q_i=3^D$ 种。同标签的两份字互换前半后各保住末点。事实上两份前段对应切口状态同余于模 $3^i$，其中 $i$ 是共同前段奇重。固定某后段字与两前段相接，若后段奇重为 $j$，两末点同余于模 $3^{i+j}$ 且同属长度 $3^{i+j}$ 的半开带，故相等。按标签计数并用 Cauchy，成功率至少为 $3^{-D}$，空表也成立。

反之若周期点无界，固定 $r$ 时 $P_r$ 仍有限，每条长度 $p\le r$ 的奇偶字由 $2^p x=3^a x+B$ 至多确定一个正回返点。可选 $r$ 使 $M=\max P_r>2$ 任意大。令 $d=\lfloor\log_3(4M)\rfloor$。所有圈内点均为模 3 单位，因为每圈有奇输入，其后奇步与偶步均留在单位内。$M$ 的圈内前驱只能为 $w=(2M-1)/3$。若 $4M<2\cdot3^d$，取 $z=M$，否则取 $z=w$。后一情形有 $4w>2M\ge3^d$ 且 $4w<8M/3<2\cdot3^d$。于是 $y=4z$ 是第 $d$ 带的单位，$Ty=2z>M$ 且 $T^2y=z\in P_r$。任何 $2n$ 步到 $y$ 的起点均入选。

固定上述 $r$ 令 $n$ 趋于无穷。没有总奇重超过 $d$ 的入选路径，因为 $2n$ 步后的值至多 $4M$。由前言 (1)，仅上述末点的起点数已为 $\gg_r n^d$，所有低层合计至多 $\sum_{i<d}\binom{2n}i=O_r(n^{d-1})$。最高层每个允许的末点均为第 $d$ 带单位，筛选只依赖末点。逐块余类计数给出在任一此末点条件下，前半奇重 $i$ 的概率趋于 $2^{-d}\binom di$。这是因为后半非空时末余数唯一指定，此层字数渐近于 $\binom ni\binom n{d-i}/q_d$，两端同样成立。故全表前半奇重也有此极限分布。

两份最高层字互换前半，总奇重之和仍为 $2d$。若双双入选，两份都只能有奇重 $d$，故原来前半奇重相同。低层所占比例趋零，所以成功率的上极限至多
$$
 4^{-d}\sum_i\binom di^2=4^{-d}\binom{2d}d=\prod_{j=1}^d(1-1/(2j)).
$$
这个乘积随 $d$ 增大趋零，违背统一正下界。这里只在固定 $r$ 后取极限，无须对不同 $r$ 统一控制起始日期。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let U : ℕ → ℕ → ℕ := fun n x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) n; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let K : ℕ → ℕ → ℕ := fun n x => ((Finset.range n).filter (fun t => U t x % 2 = 1)).card; let J : ℕ → ℕ → ℕ × ℕ := fun n x => (K n x, U n (x % (2 ^ n))); let Mix : ℕ → ℕ → ℕ → ℕ → Prop := fun n x y z =>
  (∀ j : ℕ, j < n → U j z % 2 = U j x % 2) ∧
  (∀ j : ℕ, j < n → U (n+j) z % 2 = U (n+j) y % 2)
let E : ℕ → Finset ℕ → ℕ := fun n S =>
  ((S ×ˢ S).filter (fun p => (∃ z ∈ S, Mix n p.1 p.2 z) ∧ (∃ z ∈ S, Mix n p.2 p.1 z))).card
let P : ℕ → ℕ → Prop := fun r x => 0 < x ∧ ∃ p : ℕ, 1 ≤ p ∧ p ≤ r ∧ U p x = x
let S : ℕ → ℕ → Finset ℕ := fun r n => (I (2*n)).filter (fun x => P r (U (2*n+2) x) ∧ ¬ P r (U (2*n+1) x))
((∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → U p x = x → x ≤ M) ↔ (∃ c : ℝ, 0 < c ∧ ∀ r N : ℕ, 1 ≤ r → ∃ n : ℕ, N ≤ n ∧ c * ((S r n).card : ℝ)^2 ≤ (E n (S r n) : ℝ))))
~~~

</details>

## fourth-clock-realisation

**四路等和钟差可逼近任何有限自相关混合**　数学推导　[L-collatz-fourth-clock-realisation](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-fourth-clock-realisation)

从模 n 标签与模 m 钟值的联合概率表独立抽四次。以前两标签之和等于后两标签之和为条件，记第一与第三钟值之差的条件律为 Q。概率 f 的自相关律在 t 处取 ∑ₓ f(x+t)f(x)。固定正整数 m。证明对模 m 自相关律的任意有限凸组合 P 和任意 ε&gt;0，总能选某个正整数 n 和联合概率表，使条件事件概率为正且总变差 ½∑ₜ|Q(t)−P(t)|&lt;ε。n 可依赖 P 与 ε。

<details><summary>English statement and starting points</summary>

Draw four independent copies from a joint law of a label modulo n and a clock modulo m. Conditional on the first two labels having the same sum as the last two, let Q be the law of the first clock minus the third. The autocorrelation of a law f at t is ∑ₓ f(x+t)f(x). Fix a positive integer m. Prove that for any finite convex combination P of autocorrelation laws modulo m and any ε&gt;0, some positive integer n and joint law give a positive conditioning probability and total variation ½∑ₜ|Q(t)−P(t)|&lt;ε. The modulus n may depend on P and ε.

Grouping by the common label sum expresses Q as a mixture of autocorrelations. For the converse assign separate digit positions to each component and compare collisions within one component to collisions between different components. Give an actual joint law and verify the weights after conditioning. Approximation leaves exact finite realization and restrictions from real paths to be checked separately. The within-component collisions must dominate the cross terms after normalization.

</details>

**如何着手**　按共同标签和分组，可以把任何 Q 写成自相关律的混合。反向构造先为每个分量分配独立数字位置，比较同一分量内和两个不同分量间的标签和碰撞率。证明需给联合概率表，并说明归一后各目标权为何正确。逼近的误差虽可任意小，有限标签精确实现及来自真实路径的限制仍须另查。关键是同分量内的碰撞概率要在归一时压过跨分量项。

**纸面推导**

给定 $d$ 个分量 $f_j$ 与权重 $w_j$，$0\le j<d$。取正整数 $N$，用 $B=2N+1$ 进制的 $2d$ 个数字编码标签，模数为 $n=B^{2d}$。先以概率
$$
 p_j=w_j^{1/4}/\sum_i w_i^{1/4}
$$
选 $j$。其标签的第 $2j$ 位为 1，第 $2j+1$ 位均匀取 $0,\ldots,N-1$，其余数字为零。钟按 $f_j$ 抽取，与该位数字独立。位编号从 0 起。两标签相加既不进位也不绕回，偶数位恰好记录分量的无序对，含重数。

若四份分量全是 $j$，等和概率为两对均匀数字和碰撞的概率 $b_N$，由和至多有 $2N-1$ 种取值，$b_N\ge1/(2N-1)$。这部分的未归一总质量为 $A=b_N\sum_j p_j^4>0$，内部各分量的比例正是 $w_j$。钟值独立于检验，故此部分的钟差律就是目标 $P$。

其余能通过的分量选择，两边都含相同的两个不同分量。相应的两个独立数字必须逐个相等，条件成功率为 $N^{-2}$。合计这部分未归一质量 $D\le N^{-2}$。因此总变差至多
$$
 D/(A+D)\le (2N-1)/(N^2\sum_j p_j^4).
$$
取足够大的 $N$ 得证。此构造允许标签模数增长，也未规定这些标签由真实轨道生成。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (∀ (m : ℕ) [NeZero m] (d : ℕ) (w : Fin d → ℝ) (f : Fin d → ZMod m → ℝ),
 (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 → (∀ i x, 0 ≤ f i x) → (∀ i, ∑ x, f i x = 1) →
 ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, let n := k + 1; ∃ p : ZMod n × ZMod m → ℝ,
    (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1 ∧
    (let F : ZMod m → ℝ := fun t =>
      ∑ a : ZMod n × ZMod m, ∑ b : ZMod n × ZMod m, ∑ c : ZMod n × ZMod m, ∑ d : ZMod n × ZMod m,
        if a.1 + b.1 = c.1 + d.1 ∧ a.2 - c.2 = t then p a * p b * p c * p d else 0; let Z := ∑ t, F t; 0 < Z ∧ (∑ t, |F t / Z - ∑ i, w i * ∑ x, f i (x+t) * f i x|) / 2 < ε))
~~~

</details>

## fourth-finite-label-cost

**可逼近的钟差律在有限标签下的误差下界**　数学推导　[L-collatz-fourth-finite-label-cost](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-fourth-finite-label-cost)

从模 n 标签与模 m 钟值的联合概率表独立抽四次。以前两标签之和等于后两标签之和为条件，记第一与第三钟值之差的条件律为 Q。取 m=9。概率 f 的自相关律在 t 处取 ∑ₓ f(x+t)f(x)。令 P(0)=1/2，P(±1)=P(±3)=1/8，其他位置为零。证明 P 是两个自相关律的凸组合，但每个正整数 n 和每张联合概率表都有正条件事件概率，且总变差 ½∑ₜ|Q(t)−P(t)|≥1/(144⁴n⁵)。

<details><summary>English statement and starting points</summary>

Draw four independent copies from a joint law of a label modulo n and a clock modulo m. Conditional on the first two labels having the same sum as the last two, let Q be the law of the first clock minus the third. Take m=9. The autocorrelation of a law f at t is ∑ₓ f(x+t)f(x). Put P(0)=1/2 and P(±1)=P(±3)=1/8, with zero elsewhere. Prove that P is a convex combination of two autocorrelation laws, yet for every positive integer n and every joint law the conditioning probability is positive and the total variation ½∑ₜ|Q(t)−P(t)| is at least 1/(144⁴n⁵).

Repeating a pair in reverse order always passes the equal-sum test. Use the probabilities of differences 1 and 3 to force lower bounds on several clock marginals. Look for a difference missing from the target support. Exhibit both components and track normalization by the conditioning probability. Impossibility of exact realization alone leaves the quantitative cost unproved. A single missing difference in the target supports a lower bound on total variation.

</details>

**如何着手**　每个指定的标签对若按相反次序重复出现，四份就必能通过等和检验。先用差 1 与差 3 的概率迫使若干钟值各有足够的边缘质量，再找这些钟之间不在目标支集的差。既要给出两份混合成分，也要追踪条件概率在归一化中的损失。单纯证明无法精确达到，没有给出有限标签数所要求的定量代价。总变差可由一个目标概率为零的钟差直接给下界。

**纸面推导**

取两张均匀律，支集分别为 $\{0,1\}$ 与 $\{0,3\}$，其自相关等权混合正是 $P$。

设单次钟边缘为 $\mu$，联合表为 $p$，两对标签和相等的概率为 $Z$。单对标签和只有 $n$ 种可能，故 $Z\ge1/n$。若 $Q(1)$ 或 $Q(3)$ 小于 $1/16$，单点概率差已超过 $1/16$，足够。否则对 $t=1,3$ 都有
$$
 \sum_x\mu(x+t)\mu(x)\ge ZQ(t)\ge Z/16.
$$
九项中各有一项至少 $Z/144$，因各因子至多为 1，所得两对钟值的每个点的质量都至少为 $Z/144$。

这批点中必有两点 $i,j$ 的差不在 $S=\{0,\pm1,\pm3\}$。否则将差 1 的一对平移到 $0,1$，所有其余点均属于 $S\cap(1+S)=\{0,1\}$，不可能再有差 3 的一对。

对任意标签 $a,b$，四份抽样若依次为 $(a,i),(b,j),(b,j),(a,i)$ 则必通过等和条件。不同 $(a,b)$ 的事件互斥，故
$$
 Q(i-j)\ge\frac{\sum_a p(a,i)^2\sum_b p(b,j)^2}Z
 \ge\frac{\mu(i)^2\mu(j)^2}{n^2Z}
 \ge\frac{Z^3}{144^4n^2}\ge\frac1{144^4 n^5}.
$$
概率表总变差等于正差总和，因 $P(i-j)=0$，结论成立。此下界随 $n$ 增大趋零，与逼近构造相容。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let IsMix : (ZMod 9 → ℝ) → Prop := fun P => ∃ (w : Fin 2 → ℝ) (f : Fin 2 → ZMod 9 → ℝ),
  (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∀ i x, 0 ≤ f i x) ∧ (∀ i, ∑ x, f i x = 1) ∧
  (∀ t, P t = ∑ i, w i * ∑ x, f i (x+t) * f i x)
let P : ZMod 9 → ℝ := fun t => if t = 0 then 1 / 2 else
  if t = 1 ∨ t = -1 ∨ t = 3 ∨ t = -3 then 1 / 8 else 0
IsMix P ∧ (∀ (n : ℕ) [NeZero n] (p : ZMod n × ZMod 9 → ℝ),
    (∀ x, 0 ≤ p x) → (∑ x, p x) = 1 →
    let F : ZMod 9 → ℝ := fun t =>
      ∑ a : ZMod n × ZMod 9, ∑ b : ZMod n × ZMod 9, ∑ c : ZMod n × ZMod 9, ∑ d : ZMod n × ZMod 9,
        if a.1 + b.1 = c.1 + d.1 ∧ a.2 - c.2 = t then p a * p b * p c * p d else 0; let Z := ∑ t, F t; 0 < Z ∧ 1 / ((144 : ℝ)^4 * (n : ℝ)^5) ≤ (∑ t, |F t / Z - P t|) / 2))
~~~

</details>

## fourth-full-spectrum

**最大指数谱增长同时容许绝对连续律与无原子奇异律**　数学推导　[L-collatz-fourth-full-spectrum](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-fourth-full-spectrum)

在模 3ʰ 上构造两族概率表 Pₕ、Qₕ，h 从 0 起，每个余类的质量等于高一层三个提升的质量和。对每族，Fourier 系数 Kₕ(k)=∑ₓPₕ(x)exp(2πikx/3ʰ) 或其 Q 版本均须实非负，且任意实数 p&gt;0 都有 (∑ₖ Kₕ(k)^p)^(1/h)→3，k 遍历整层。要求每给 ε&gt;0 存在 δ&gt;0，使任一层中至多 δ·3ʰ 个余类的 P 质量总和小于 ε。同时 Qₕ 的最大单点质量与正质量余类所占比例都趋零。

<details><summary>English statement and starting points</summary>

Construct two families Pₕ,Qₕ of probability tables modulo 3ʰ for h≥0. Each residue receives the sum of its three lifts at the next level. In both families require all Fourier coefficients Kₕ(k)=∑ₓPₕ(x)exp(2πikx/3ʰ), or the Q version, to be real and nonnegative, with (∑ₖ Kₕ(k)^p)^(1/h)→3 over the full grid for every real p&gt;0. For each ε&gt;0 require some δ&gt;0 so that at any level every set of at most δ·3ʰ residues has P mass below ε. Require both the largest Qₕ mass and its fraction of occupied residues to tend to zero.

View compatible tables as finite projections of a 3-adic law. Try mixing uniform subgroup laws, then build the other family from a difference of two independent variables using sparse digits. Check signs, all positive powers and both mass conditions. Such examples show that the exponential rate alone cannot distinguish measure types. No trajectory recurrence is imposed. The tables must agree exactly under projection, so check how the construction passes from each level to the preceding one.

</details>

**如何着手**　相容表可看作三进概率的有限投影。尝试混合子群上的均匀律，再用稀疏数字上的独立随机数之差构造另一族。核查所有频率的符号、所有正次幂和及两种不同的质量分布。若能同时满足，就说明指数率无法单独区分测度类型。没有附加真实轨道的递推要求。概率表必须在每次向低层投影时精确相容，逐层各自构造一张表还不够。

**纸面推导**

这里用相容的有限余类概率描述三进概率。每个模 $3^h$ 余类是一个柱集，归一 Haar 测度给它 $3^{-h}$ 的质量。实部记为 $K_h(k)$，下面两个构造的虚部都为零。

**绝对连续的一族。** 以概率 $w_j=1/((j+1)(j+2))$ 选择 $j\ge0$，取 $3^j$ 的三进倍数上的均匀律。每个分量的 Haar 密度为 $3^j$ 乘该子群的指示，且 $\sum_jw_j=1$，故混合给出绝对连续概率。投影到第 $h$ 层就是在模 $3^h$ 的 $3^j$ 倍数上均匀取值。相容性直接由投影得到。对给定 $\varepsilon$ 先取 $J$ 使 $j>J$ 的总权小于 $\varepsilon/2$，前面各项的混合密度至多 $3^J$。取 $\delta=\varepsilon/(2\cdot3^J)$ 得题设的一致控制。子群平均的 Fourier 系数为 0 或 1，分别对应该特征标在子群上非平凡或平凡。因此所有系数介于 $\sum_{j\ge h}w_j=1/(h+1)$ 和 1，任意固定 $p>0$ 的幂和介于 $3^h(h+1)^{-p}$ 和 $3^h$，取 $h$ 次方根得 3 的极限。

**无原子奇异的一族。** 令 $X$ 的三进数字仅在位置 $j^2-1$，$j=1,2,\ldots$，独立均匀取 $0,1,2$，其他位全零，最低位编号为 0。令 $Q$ 为 $X-X'$ 的律，$X'$ 为独立副本。逐层取模即得相容概率。Fourier 系数是 $X$ 对应系数的模平方，均在 $[0,1]$ 内。

写 $a=\lfloor\sqrt h\rfloor$。模 $3^h$ 的 $X$ 均匀取 $3^a$ 个值。给定 $X'$ 时任一差值的概率至多 $3^{-a}$，故 $Q_h$ 最大单点质量趋零。支集至多 $3^{2a}$ 个余类，所占比例趋零。这些支集的柱集并随层数递减，交集承载全部 $Q$ 质量而 Haar 测度为零。单点质量在每层都不超过该层最大余类质量，故无原子。

有限 Fourier 正交性或几何级数求和给
$$
 3^{-h}\sum_k K_h(k)=Q_h(0)=3^{-a}.
$$
$p\ge1$ 时，由 Jensen，$3^{-h}\sum_k K_h(k)^p\ge3^{-ap}$。$0<p<1$ 时左端至少为 $3^{-a}$。上界均为 1，因 $a/h\to0$，所有这些幂和的 $h$ 次方根也趋于 3。

所以即便所有正次幂和都取到最大指数增长率，仍不能仅据此判别测度类型。构造不要求动力学递推，也未断言存在对应的快捷轨道。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let D : ℕ → Finset ℕ := fun h => Finset.range (3^h)
let θ : ℕ → ℕ → ℕ → ℝ := fun h k x => 2 * Real.pi * k * x / (3 : ℝ)^h
let K : (ℕ → ℕ → ℝ) → ℕ → ℕ → ℝ := fun P h k => ∑ x ∈ D h, P h x * Real.cos (θ h k x)
let Good : (ℕ → ℕ → ℝ) → Prop := fun P =>
  (∀ h, (∀ x ∈ D h, 0 ≤ P h x) ∧ (∑ x ∈ D h, P h x) = 1 ∧
    (∀ x ∈ D h, P h x = ∑ j ∈ Finset.range 3, P (h+1) (x + j*3^h)) ∧
    (∀ k ∈ D h, 0 ≤ K P h k ∧ (∑ x ∈ D h, P h x * Real.sin (θ h k x)) = 0)) ∧
  (∀ p : ℝ, 0 < p → Filter.Tendsto (fun h => Real.rpow (∑ k ∈ D h, Real.rpow (K P h k) p) (1 / (h : ℝ))) Filter.atTop (nhds 3))
∃ P Q : ℕ → ℕ → ℝ, Good P ∧ Good Q ∧
  (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (h : ℕ) (A : Finset ℕ), A ⊆ D h → (A.card : ℝ) ≤ δ * (3 : ℝ)^h → (∑ x ∈ A, P h x) < ε) ∧
  (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ h : ℕ, N ≤ h →
    (∀ x ∈ D h, Q h x < ε) ∧ ((((D h).filter (fun x => 0 < Q h x)).card : ℝ) < ε * (3 : ℝ)^h)))
~~~

</details>
