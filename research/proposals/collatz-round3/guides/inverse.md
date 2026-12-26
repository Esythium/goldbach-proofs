# 逆间距与短窗里的同步前驱

[全辑索引](../README.md) · [逆间距的分布与局部重数](inverse_plus.md) · [从硬截断到几何加权的逆路径检验](inverse_extra.md)

本页列出数学题面和研究提示。折叠的 Lean 部分是需要证明的命题类型。条件定理只证明显式前提下的结论。

- [一段尺度只选一次的短窗判据](#inverse-window-criterion)　等价定理
- [任意位置短窗内的单末点重数上界](#inverse-suffix-count)　数学推导

短窗口给出检验真实周期点的办法。另一组题在末点不必周期的情形下，估计每个指定末点有多少前驱。单位末点必须不被 3 整除。

取快捷步 $T(2u)=u$、$T(2u+1)=3u+2$，$T^0x=x$。下文所有起点和末点均为整数，所有步数为非负整数。令
$$
 I_n=[2^n,2^{n+1})\cap\mathbb N,\qquad N_n(y)=\#\{x\in I_n:T^nx=y\}.
$$
$K_n(x)$ 数时刻 $0\le t<n$ 的奇输入。第 $k$ 层的合格末点指 $k\ge1$、$3^k<y<2\cdot3^k$ 且 $3\nmid y$。单位专指不被 3 整除的正整数。记 $q_k=2\cdot3^{k-1}$，$C(n,k)=\binom nk$，$n<k$ 时取零。$F_3$ 是全体正周期点存在统一上界。

## 统一的三个基本事实

**仿射式与商。** 设 $0\le t_1<\cdots<t_s<n$ 是全部奇输入位置。逐步乘回分母，
$$2^n T^n x=3^s x+\sum_{i=1}^s3^{s-i}2^{t_i}.$$
更精确的整数商恒等式为
$$\lfloor T^n x/3^s\rfloor=\lfloor x/2^n\rfloor.$$
由 $n$ 归纳。若 $x=2^{n+1}a+r$ 且 $0\le r<2^{n+1}$，前 $n$ 步与 $r$ 同奇偶，末差 $2\cdot3^s a$，此处 $s=K_n(x)$。归纳假设给 $T^nr<2\cdot3^s$。再走一步，末差变成 $3^{K_{n+1}(x)}a$，余量严格小于 $3^{K_{n+1}(x)}$，奇支时用 $(3(2\cdot3^s-1)+1)/2<3^{s+1}$。零步显然。故 $x\in I_n$ 且 $s>0$ 时，末点在第 $s$ 层。左端严格是因为末次奇输入的像模 3 为 2，此后保持单位。不同层不交，$s=0$ 只到 1。

**逆间距。** 从当前末点 $z$ 回读距离最近的奇输入，间距 $b\ge1$ 包括奇步本身。前驱为 $u=(2^bz-1)/3$，要求 $2^bz\equiv1\pmod3$；如果之后还要反推奇输入，另要求 $2^bz\not\equiv1\pmod9$。这正是保证 $u$ 为正奇数和在需要时仍是单位的条件。记 $G(k,n,z)$ 为从 $z$ 出发的合法 $k$ 间距串总和至多 $n$ 的条数。余下步数在起点端补成偶输入。正向读奇位置与这个过程互逆，故 $G$ 也等于所有正整数中走 $n$ 步到 $z$ 且奇输入数为 $k$ 的起点数。若 $z=y$ 为第 $k$ 层合格末点，整数商恒等式给 $G(k,n,y)=N_n(y)$。

**秩标签。** 在每个状态对合法间距从小到大编号，自 1 开始。非末次第 $j$ 个合法间距在 $[3j-3,3j+1]$，因为每六个相继位置有两个合格偏移，在六项块中第一个在 1 到 4，第二个在 3 到 6。末次只需一个奇偶类，在 $[2j-1,2j]$。把一条路径的每个秩 $j$ 分别展开成标签 $w(j-1)+1,\ldots,wj$，其中非末次 $w=3$，末次 $w=2$。每条路径正有 $q_k$ 组标签，每个标签与间距差至多 3。标签逐个可唯一解码。以部分和把总和不超过 $u$ 的正标签向量对应到 $\{1,\ldots,u\}$ 的 $k$ 元子集，得
$$\binom{\max(0,n-3k)}k\le q_kG(k,n,z)\le\binom{n+3k}k$$
对所有正单位 $z$ 和 $k\ge1$ 成立。这些事实也可对照公开题 return-quotient、gap-fibre、gap-coding 及 gap-boxes。

### 同窗构造的一个特例（inverse-compact-packet）

在自然数上，快捷映射 T 对偶数减半，对奇数 x 取 (3x+1)/2。给定正整数 k、整数 n≥7k 以及不被 3 整除的整数 3ᵏ<y<2·3ᵏ。证明能选一个非负整数 a，使 [2ⁿ,2ⁿ⁺¹) 和 [a,a+2^(7k)) 的交集中至少有 C(2k,k) 个不同整数 x。每个 x 走 7k 步都恰到 2^(n−7k)y，走 n 步都恰到 y。这里 C 是二项式系数，不要求 y 回返。

令 $m=7k$，$z=2^{n-m}y$。对每个总和不超过 $2k$ 的正整数向量 $(j_1,\ldots,j_k)$，从 $z$ 逆推。当前值为 $u$ 时，取第 $j_i$ 小的正间距 $b$，使 $2^bu$ 模 9 为 4 或 7，再把当前值换成 $(2^bu-1)/3$。这样连最后一次也留下正奇数单位。模 9 的幂循环为 $2,4,8,7,5,1$，故每六项恰有两项可取，两项同奇偶，位置至多为 4 和 6。因此第 $j$ 项至多为 $3j+1$，共花至多 $7k$ 步。余下步数全逆用偶支。每个奇输入后到上一状态的间距能从正向轨道唯一读回，因而可恢复全部秩。对部分和选位，得到恰有 $\binom{2k}k$ 个不同起点。每个起点在前 $m$ 步有 $k$ 个奇输入，之后再折半 $n-m$ 次到 $y$。

整数商恒等式给出 $\lfloor x/2^n\rfloor=\lfloor y/3^k\rfloor=1$，证明见导读开头。若前 $m$ 步的奇输入位置依次为 $t_1<\cdots<t_k$，则
$$2^ny=2^mz=3^kx+\sum_{j=1}^k3^{k-j}2^{t_j}.$$
右端的和介于 0 和 $3^k(2^m-1)$ 之间。所有起点和同一个实数 $2^ny/3^k$ 的差都在 $[-(2^m-1),0]$ 内，取最小起点为 $a$ 即可。

这也是 [inverse-common-packet](inverse_plus.md#inverse-common-packet) 的特例。取 $m=7k$、$h=d=0$，余类全取。前 $k-1$ 个秩之和为 $r\le2k-1$ 时，用秩减一作分量，费用至多 $3r+k-1$，故最后可用的名额至少有 $2k-r$ 个。遍历这些秩即覆盖总和不超过 $2k$ 的正整数向量。

### 间距偏移的边缘分布（inverse-gap-marginals）

取 k≥1、正整数 y 且 3∤y。固定 k 个非负整数 hᵢ，位置从 0 到 k−1。各取 vᵢ∈{1,…,18}，从 z₀=y 出发，置 bᵢ=18hᵢ+vᵢ，要求 zᵢ₊₁=(2^bᵢ zᵢ−1)/3 为整数，除最后一次外须不被 3 整除。任选不含位置 0 且无相邻位置的集合 J，在其上任意预定 vᵢ。证明满足所有条件的向量个数乘 2·3^(k−1) 恰等于 18^(k−|J|)。允许 J 为空。

固定 $h$。从任意正单位出发，非末位的 18 个偏移中恰有 6 个合法，末位有 9 个。逐步在合法偏移中等概率选择，即为所有合法向量的均匀分布。其总数是 $6^{k-1}9=18^k/q_k$。

在任意非末位，$2^b z$ 模 27 在 18 个偏移上恰好遍历全部单位，因为 $2^9\equiv-1$ 且 $2^6\equiv10\pmod{27}$，2 的阶是 18。通过筛选的值为 $1+3u$，其中 $u$ 遍历模 9 的 6 个单位。因此更新值模 9 均匀。对下一位的任一指定偏移，若为非末位，恰有 2 个单位使它允许，允许时取到它的概率为 $1/6$。若为末位，相应为 3 个和 $1/9$。两种情形均得 $1/18$。

于是给定位置 $i-1$ 之前的一切选择，指定 $i>0$ 处偏移的概率都是 $1/18$，这里保留 $i-1$ 处随机。按从左到右的顺序条件化，$J$ 中较早的约束均只涉及 $i-2$ 及更早的位置，故联合概率为 $18^{-|J|}$。乘以上述总数即可。$k=1$ 只能取空集，给出 9 个选择。在 [inverse-block-threshold](inverse_plus.md#inverse-block-threshold) 取 $L=1,B=18$ 即为此例。该题用 0 至 17 表示偏移减一。

### 移动深度的初等一致界（inverse-moving-depth）

在非负整数上，快捷映射 T 对偶数减半，对奇数 x 取 (3x+1)/2。令 Nₙ(y) 为区间 [2ⁿ,2ⁿ⁺¹) 内走 n 步恰到 y 的整数个数。任给正整数 k,d,n，满足 k≤d² 和 n≥2000kd，对每个不被 3 整除的整数 3ᵏ<y<2·3ᵏ，证明 |2·3^(k−1)Nₙ(y)/C(n,k)−1|≤2000kd/n，其中 C 是二项式系数。所有参数可以一起变化，无回返假设。

对固定 $k,d,n,y$，考虑两种计数。第一种是在每个坐标取任意正整数 $b_i$ 且总和至多 $n$，其数为 $C=\binom nk$。第二种另加逆间距合法条件，每条合法路径给权 $q_k$，其总数为 $Q=q_kN_n(y)$。这个等式见导读开头的逆间距双射。把 $b_i$ 唯一写成 $18h_i+v_i$，$h_i\ge0$，$1\le v_i\le18$。先固定 $h$ 而不限制总和，两种计数的权和均为 $18^k$。各自归一为概率。第一种各位置独立均匀，第二种由不相邻位置定理，去掉首位后，奇下标组内部、偶下标组内部各自独立均匀。

**块内尾界。** 写 $V=\sum v_i$，$X_i=2v_i-19$。对任一非首位，$X_i$ 对称，$|X_i|\le17$，故
$$\mathbb E e^{tX_i}\le\cosh(17t)\le e^{17^2t^2/2}.$$
最后一步逐项比较幂级数，利用 $(2j)!\ge2^jj!$。首位只用绝对界。对余下两组指数的乘积用柯西不等式，组内分解，得
$$\mathbb E e^{t(2V-19k)}\le \exp(17|t|+17^2t^2(k-1)).$$
取 $t=\pm1/(17d)$，右侧至多 $e^2<8$。任给整数 $j\ge0$，$V$ 偏离 $19k/2$ 至少 $18jd$ 的**每个单侧**概率至多 $8 e^{-36j/17}\le8\cdot4^{-j}$。这一步对两种计数的每张表分别成立。

**按总块号求和。** 置 $s=\lfloor(n-19k/2)/18\rfloor$，$B(u)=\binom{u+k}k$ 对 $u\ge0$，负数时取零。$B(u)$ 是总块号 $H=\sum h_i\le u$ 的向量数。令 $\rho=kd/(s+1)$。由 $n\ge2000kd$ 得 $s+1>n/19$，故 $0<\rho<1/100$。忽略偏移随机性、只计 $H\le s$ 的基准值为 $B_*=18^k B(s)$。

任一计数比基准**新增**的部分，按 $s+jd<H\le s+(j+1)d$ 分带。若通过总长筛选，则 $V<19k/2-18jd$。**损失**部分按 $s-(j+1)d<H\le s-jd$ 分带，未通过时 $V>19k/2+18jd$。每带各用上述单侧界。右边第 $j$ 带的块向量数至多
$$ B(s) e^{j\rho}(e^\rho-1)\le B(s)2^j\,2\rho,$$
因为 $u\ge s$ 时 $B(u+d)/B(u)\le(1+d/(s+1))^k\le e^\rho$。左边任一带至多 $d[B(s)-B(s-1)]=d k B(s)/(s+k)\le \rho B(s)$，用的是差分非负不减，对负下标也成立。分别求和，新增量至多 $32\rho B_*$，损失至多 $(32/3)\rho B_*$。对 $C,Q$ 各有 $|C-B_*|,|Q-B_*|\le32\rho B_*$，不需假定不同块表共用同一偏移分布。

最后
$$|Q/C-1|\le\frac{64\rho}{1-32\rho}\le100\rho<1900kd/n\le2000kd/n.$$
取 $d=\lceil\sqrt k\rceil$，若 $k=o(n^{2/3})$ 且 $k\ge1$，则假设最终满足且误差趋零。尤其 $k^2/n$ 有界时，不再只剩两条分离的指数界。

移动深度还可由 [inverse-endpoint-bias](inverse_plus.md#inverse-endpoint-bias) 与已有的 gap-relative 分区处理。这里保留按偏移分组的初等推导。

## inverse-window-criterion

**一段尺度只选一次的短窗判据**　等价定理　[L-collatz-inverse-window-criterion](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-inverse-window-criterion)

在正整数上，快捷映射 T 对偶数减半，对奇数 x 取 (3x+1)/2。W(n,a) 计数 [2ⁿ,2ⁿ⁺¹) 与 [a,a+n) 交集中的整数 x，使 y=Tⁿx 满足 Tᵖy=y，其中 1≤p≤n 可随 x 变化。证明下述条件与全体正周期点有共同上界等价。对每个充分大的自然数 k，存在一个整数 2^(7k)≤n≤2^(9k)，使所有非负整数 a 同时满足 W(n,a)⁵≤n。允许 y 在第 n 步以前就已出现。本题只证等价。

<details><summary>English statement and starting points</summary>

Use the shortcut map T on positive integers, halving evens and sending odd x to (3x+1)/2. Let W(n,a) count integers x in the intersection of [2ⁿ,2ⁿ⁺¹) and [a,a+n) for which y=Tⁿx satisfies Tᵖy=y for some 1≤p≤n depending on x. Prove that all positive periodic points are bounded by one constant if and only if for every sufficiently large natural k there is an integer 2^(7k)≤n≤2^(9k) for which W(n,a)⁵≤n holds simultaneously for all integers a≥0. Earlier visits to y are allowed. Only the equivalence is required.

Use the proved return-band quotient to bound the total number of odd inputs under a global height bound. Within a window read a short parity prefix that distinguishes the starts. In the other direction, use a cycle maximum and its predecessor to select an endpoint in an admissible layer. The inverse-compact-packet construction must force a violation for every n in the indicated range, allowing the window to move and keeping the return time within n. Supply both directions. A refutation must separate the two global properties. The equivalence connects the local bound to bounded periodic points without proving that bound.

</details>

**如何着手**　先用 return-band 的整数商界住有限周期点情形的总奇输入数，窗内只读足以区分起点的短奇偶前缀。逆向从大圈峰值 M 走回圈内前驱，取位于某一合格层的周期点。用 inverse-compact-packet 的构造在整段尺度逐个制造超额窗口。每个 n 可用不同窗口，回返期限却不能超出 n。交付两个方向，若有反例需分离两个全称性质。等价式把局部上界送到 F₃，但未取得这条上界。

**纸面推导**

先设所有正周期点均不超过 $M$，取自然数 $D$ 使 $3^{D+1}>M$。被计起点在前 $n$ 步的奇输入总数至多 $D$，因为整数商恒等式给出 $3^{K_n(x)}\le T^nx$。设 $n\ge2$，取最小整数 $m$ 使 $2^m\ge n$，有 $m\le n$。同一窗口中的不同整数不可能模 $2^m$ 同余。相同的前 $m$ 步奇偶字必给出模 $2^m$ 同余，因两轨道仿射式相减得 $2^m\mid3^i(x-x')$，其中 $i$ 为该字的奇输入数。故
$$W(n,a)\le\sum_{i=0}^D\binom mi\le (m+1)^D.$$
最后可把位置按递增顺序列出，以额外符号补足 $D$ 位。固定 $D$ 后，$(m+1)^{5D}\le 2^{m-1}<n$ 对充分大 $m$ 成立，所有充分大 $n$ 乃至所需的一次选择均可用。

反设周期点无界。任选一只峰值 $M$ 充分大的正整数圈，取最小周期 $p$，一周有 $p$ 个不同的正整数且均不超过 $M$，故 $p\le M$。圈上不可能全偶，只要有一步奇输入，其像模 3 为 2，之后始终为单位，故全圈为单位。写 $3^k<M<3^{k+1}$。若 $M<2\cdot3^k$ 则取 $y=M$。否则 $M>2\cdot3^k$，圈内前驱不可能为 $2M$，所以取 $y=(2M-1)/3$，仍有 $3^k<y<2\cdot3^k$。两者均为该圈上的单位。这种 $k$ 任意大。

对每一个 $2^{7k}\le n\le2^{9k}$，有 $p\le M<3^{k+1}\le n$。紧簇构造在长度 $2^{7k}\le n$ 的一个窗口中给出至少 $\binom{2k}k$ 个起点，均走 $n$ 步到这个 $y$。扩成长度 $n$ 仍保留。中央项最大，故 $\binom{2k}k\ge4^k/(2k+1)$。当 $k\ge32$，有 $(2k+1)^5<2^k$，在 32 处直接验算，逐次左侧比值至多 $(67/65)^5<2$。于是 $W(n,a)^5>2^{9k}\ge n$。整段无一合格 $n$，与所需量词矛盾。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let P : ℕ → ℕ → Prop := fun n y => 0 < y ∧ ∃ p : ℕ, 0 < p ∧ p ≤ n ∧ Tn p y = y; let W : ℕ → ℕ → ℕ := fun n a => ((I n).filter (fun x => a ≤ x ∧ x < a + n ∧ P n (Tn n x))).card; ((∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → Tn p x = x → x ≤ M) ↔ (∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∃ n : ℕ, 2 ^ (7 * k) ≤ n ∧ n ≤ 2 ^ (9 * k) ∧ ∀ a : ℕ, (W n a) ^ 5 ≤ n)))
~~~

</details>

## inverse-suffix-count

**任意位置短窗内的单末点重数上界**　数学推导　[L-collatz-inverse-suffix-count](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-inverse-suffix-count)

自然数上的快捷映射 T 对偶数减半，对奇数 x 取 (3x+1)/2。任取非负整数 m,n,a，正整数 k 和不被 3 整除的整数 3ᵏ&lt;y&lt;2·3ᵏ。令 U 为 [2ⁿ,2ⁿ⁺¹) 与 [a,a+2ᵐ) 的交集中满足 Tⁿx=y 的整数个数。证明 2·3^(k−1)U 不超过从 r=0 到 k 的 (3(2k+1))ʳ C(m+5k,k−r) 之和，其中 C 为二项式系数。m 和 n 无先后要求，窗口可为空。

<details><summary>English statement and starting points</summary>

Use the shortcut map T on natural numbers, halving evens and sending odd x to (3x+1)/2. Take nonnegative integers m,n,a, a positive integer k and an integer 3ᵏ&lt;y&lt;2·3ᵏ not divisible by 3. Let U count integers x in [2ⁿ,2ⁿ⁺¹) intersected with [a,a+2ᵐ) such that Tⁿx=y. Prove that 2·3^(k−1)U is at most the sum from r=0 to k of (3(2k+1))ʳ C(m+5k,k−r), with C binomial. No order on m,n is imposed. Empty windows are allowed.

The proved gap-boxes estimate bounds a full prefix at a prescribed unit endpoint and odd count. Cut at m+2k and read later odd positions backwards. After fixing the positions already read, compare the remaining affine remainders for two starts to bound the range of the next exponent. Each branch leaves a fixed prefix endpoint. Sum by remaining odd count, including an all-even prefix and cuts beyond the endpoint. A counterexample must specify a true window and endpoint. This controls local multiplicity at one endpoint, leaving the sum over periodic endpoints unresolved.

</details>

**如何着手**　已有 gap-boxes 给定奇输入数和任意单位末点的整段上界。先在 m+2k 处截断，倒读更晚的奇位置。固定已经读出的这些位置，比较两起点剩余的仿射余项，限制下一位置可在多宽的指数区间内变化。每支留下一个确定的前段末点，再按剩余奇输入数求和。交付应包含截断晚于终点和前段全偶的情形。若发现反例请保留真实窗口与末点。此界衡量紧簇之外的单末点重数，未控制所有周期末点的总量。

**纸面推导**

带内商恒等式使每个被计起点恰有 $k$ 个奇输入。令 $l=\min(n,m+2k)$，按在 $[l,n)$ 的奇位置数 $r$ 分类，再从右向左冻结这些位置。某分支已固定后 $k-j$ 个奇位置而还有一个晚位置待定时，余项为
$$R(x)=2^ny-3^kx-\sum_{i=j+1}^k3^{k-i}2^{t_i}=\sum_{i=1}^j3^{k-i}2^{t_i}.$$
若 $t_j=t$，有 $2^t\le R(x)<3^k2^t$，上界用 $\sum_{i=1}^k3^{k-i}<3^k$。该分支中任意两余项相差小于 $3^k2^m$。此时 $l=m+2k$，取 $t$ 的最小可能值 $t_*$，则 $3^k2^m\le2^{t_*}$，进而
$$2^t<(3^k+1)2^{t_*}\le 2^{t_*+2k}.$$
因此可取的 $t$ 至多有 $2k+1$ 个。这是对下一位置的分支数上界，不要求不同分支的候选区间相同。总计至多 $(2k+1)^r$ 个后缀。

每个后缀及 $y$ 确定至多一个第 $l$ 步状态 $z$，因为给定奇偶类型后一步至多有一个原像。令 $s=k-r$。若 $s=0$，只有全偶前段，计数至多 1。若 $s>0$，$z$ 为单位，按合法逆间距得到 $G(s,l,z)$ 个前段。由导读的秩编码，$q_sG(s,l,z)\le\binom{l+3s}{s}\le\binom{m+5k}s$，无须 $z$ 在原带。$q_k/q_s=3^r$，而 $s=0$ 时 $q_k\le3^r$。逐支求和得到题面。若 $l=n$，直接用 $r=0$ 项即可。对固定 $k$，主项为 $m^k/(q_k k!)$，其余只贡献 $O_k((1+m)^{k-1})$，不含环境步数 $n$。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let q : ℕ → ℕ := fun k => 2 * 3 ^ (k - 1); ∀ k n m a y : ℕ, 0 < k → 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 → q k * ((I n).filter (fun x => a ≤ x ∧ x < a + 2 ^ m ∧ Tn n x = y)).card ≤ (Finset.range (k + 1)).sum (fun r => (3 * (2 * k + 1)) ^ r * Nat.choose (m + 5 * k) (k - r)))
~~~

</details>
