# 用着色和回返日期读取有限圈

[全辑索引](../README.md) · [正整数回返与二元着色](trace.md)

本页列出数学题面和研究提示。折叠的 Lean 部分是需要证明的命题类型。条件定理只证明显式前提下的结论。

- [有预定颜色时局部边模式的全部延拓](#trace-pinned-edges)　数学推导
- [相邻两次加权着色和读出峰值与两种周期](#trace-peak-clocks)　等价定理
- [中带极限的绝对收敛乘积](#trace-bulk-limit)　数学推导
- [用一行异色计数判定圈长倒幂和的收敛](#trace-dyadic-mass)　等价定理
- [随机边符号下删边行列式的平方和](#trace-signed-deletion)　数学推导
- [一个无穷秩判据的短方阵证书](#trace-gram-certificate)　数学推导
- [只给有限批日期的合计迹何时能恢复所有圈长重数](#trace-clock-inversion)　等价定理
- [异色比例逼近两端时的条件增长界](#trace-moving-tolerance)　条件定理

$T$ 是正整数上的快捷步，偶数折半，奇数 $x$ 变为 $(3x+1)/2$。自然数含零，$T^0$ 是恒等。取 $V_n=\{3,\ldots,6n+2\}$，$E_n=\{x\in V_n:T(x)\le6n+2\}$，$m=5n$。小写字母 $n$ 固定时可略去下标。$E$ 中的源代表边 $x\to T(x)$，有 $3n$ 个偶源和 $2n$ 个奇源。边 $4\to2$ 计入，2 固定白色，$V$ 的 $6n$ 个点自由着色。记 $H(n,r)$ 为恰有 $r$ 条异色边的着色数，$B(n,r)=2^n\binom mr$。

完整圈指完全留在 $V_n$ 的本原圈，每只按最短正周期走一周，循环移位只数一次。记 $I_n=\{S\subseteq E_n:T(S)=S\}$。每个不变集上的 T 是有限置换，故它恰为若干完整圈的并。空并也算。$Z_n(z)=\sum_{S\in I_n} z^{|S|}=\prod_C(1+z^{|C|})$ 对本图全部完整圈取积。全体正周期点有界记为 $F_3$，等价于非平凡完整圈的总数随 $n$ 有界，容许有限多个非平凡圈。

本组先考察局部已知的颜色能否补齐，再看两个相邻上界之间新出现的峰。有限矩阵和稀疏日期还可以揭示圈长。后文逐渐缩小异色比例，用同一行的多个层数检验圈长上的加权和。这些都是有限恒等式、归约或列明前提的估计，尚未证明 $F_3$。

### 异色层比较的共同计算

以下补足各题使用的有限公式和极限估计。设 $0\le r\le m$，从恰有 r 个负号的 m 个符号中，无放回均匀取 a 个，令 $k_a(m,r)$ 为其乘积的期望。固定 R 为 r 条边的集合，异色边恰为 R 的概率是
$$
 2^{-m}\mathbb E\prod_{x\in E}(1+(-1)^{1_{x\in R}}\sigma_x\sigma_{Tx}),
$$
其中所有自由点的符号独立均匀，$\sigma_2=1$。展开后每个选中源至少还须收到一条选中的入边，否则该符号出现奇数次，平均为零。边数与选中源数相等，故各收一条，只有 $S\in I_n$ 留下，贡献 $(-1)^{|R\cap S|}$。平均遍历所有 R 即得
$$
 \frac{H(n,r)}{B(n,r)}=\sum_{S\in I_n} k_{|S|}(m,r).
$$
写 $p=r/m$，$c=1-2p$，下文用到 p 时 n 均为正。$k_0=1,k_1=c$。前 a 次的乘积乘余下所有符号的和，再取期望，给
$$
 (m-a) k_{a+1}=mc k_a-a k_{a-1}\qquad(1\le a<m).
$$
因为从总和中扣去每个已抽符号时该符号的平方等于 1。

一切 $S\in I_n$ 的大小都同时为 $o(m)$，无需假定 $F_3$。事实上任意固定的 $T^t$ 在正周期点上单射，合流后走至共同正返回日即可。固定 t，若前 t 个输入有 w 个奇数，则 $T^t x=3^w x/2^t+O_t(1)$，由分支逐步展开即得。$x\le X$ 中 $w\le3t/5$ 的正周期点至多 $(3^{3/5}/2)^t X+O_t(1)$ 个。其余字以 $(3/2)^w$ 加权，总字数至多 $(5/2)^t/(3/2)^{3t/5}$。同字的两起点末差为初差乘 $3^w/2^t$，故每字只占一类模 $2^t$ 的起点。先取 $X\to\infty$，正周期点上密度至多
$$
 (3^{3/5}/2)^t+\bigl((5/4)/(3/2)^{3/5}\bigr)^t.
$$
两底均小于 1。令 t 趋于无穷得零密度，再取 $X=6n+2$，由每个不变集只含周期点得证。

递推给出两项后续用法。

1. 若 $0\le p\le1/4$，记 $b=1-3p$。由 $b\le k_a/k_{a-1}\le c$ 且 $k_{a-1}>0$ 推下一比值至多 c，因为 $1/c\ge c$。下界 b 只要 $mp\ge a(1/b-b)$，这由 $1/b-b=(6p-9p^2)/b\le24p$ 在 $a\le m/24$ 内成立。故所有充分大的 n 上同时有
$$
 Z_n(1-3p)\le H(n,r)/B(n,r)\le Z_n(1-2p).
$$
2. 若 $|1-2p|\le c_0<\beta<1$，三项递推给 $|k_a|\le\beta^a$ 直到所有需要的阶数。初值直接成立，归纳步只需 $m(\beta^2-c_0\beta)\ge a(1+\beta^2)$，由上述一致的 $o(m)$ 保证。这里不要求核为正。

## trace-pinned-edges

**有预定颜色时局部边模式的全部延拓**　数学推导　[L-collatz-trace-pinned-edges](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-trace-pinned-edges)

在正整数上，快捷步 T 使偶数减半，将奇数 x 送到 (3x+1)/2。设 Vₙ={3,…,6n+2}，Eₙ={x∈Vₙ | T(x)≤6n+2}。给 Vₙ 的点任意黑白着色，2 固定白色。称 x∈Eₙ 和 T(x) 颜色不同时边 x 异色。取 n≥0，R⊆J⊆Eₙ。只要求 J 上恰有 R 异色。预先指定 A⊆Vₙ∪{2} 的颜色，2∈A。沿 J 中的边从 A 出发，遇 R 就翻色，允许零步，记触及的 Vₙ 内点集为 U。证明若某个 T(S)=S 的 S⊆J 与 R 交于奇数条边，或两条这种路径给同一点不同颜色，则无解。其余情形的着色数是 2 的 |Vₙ∖(J∪U)| 次幂乘满足 T(S)=S 的 S⊆J∖U 的数量，含空集。

<details><summary>English statement and starting points</summary>

On positive integers let T halve even x and send odd x to (3x+1)/2. Write Vₙ={3,…,6n+2}, Eₙ={x∈Vₙ | T(x)≤6n+2}. Color Vₙ black or white and fix 2 as white. Edge x∈Eₙ disagrees if x and T(x) have different colors. For n≥0 take R⊆J⊆Eₙ. Require exactly R to disagree within J. Prescribe colors on A⊆Vₙ∪{2} with 2∈A. Follow edges of J from A, flipping at R, allowing zero steps. Let U be the set of reached vertices in Vₙ. Prove there are no solutions if any S⊆J with T(S)=S meets R oddly or two such paths assign different colors to the same endpoint. Otherwise the count is 2 to the power |Vₙ∖(J∪U)| times the number of S⊆J∖U with T(S)=S, including the empty set.

Start by propagating the prescribed colors. Check two branches that enter the same cycle, then classify the remaining forward chains. Prove both impossibility and the exact count, including 2 and chains that simply end. Taking J to be all edges counts a given pattern. Partial J allows tests of conditional bias. Checking one path at a time can miss conflicting pins.

</details>

**如何着手**　可先在从预定点到达的顶点上写出强制颜色。检查沿两条树枝进入同一个圈时的相容性，再逐个考察未定点的前向链。需要交付不相容时的排除和相容时的确切重数，包括固定 2 和自然终止的链。把 J 取为全体边就能逐个核算指定异色模式，局部 J 还能检验未观测边是否带来偏差。只查单条路径会漏掉多个预定点会合时的冲突。

**纸面推导**

每走过 R 中的一条边，颜色翻一次。在任一圈上必须翻偶数次，有限不变集分解成圈，故第一条件必要。第二条件是同一顶点颜色唯一性的要求。

反过来，先给 $A\cup U$ 着色。零步保留预定值，路径比较保证赋色无歧义。已触及点的每条 J 边可再延长一步，所以这些边都合格。处理其余点时，有三类前向链。

* 首次遇到已着色点，包括可能遇到 2，便从该点逐边倒推。
* 在没有 J 出边的未触及点处停止。每个这样的终点可自由选一次颜色，共 $|V_n\setminus(J\cup U)|$ 个。
* 首次重复，进入一个完整留在 $J\setminus U$ 的圈。该圈与 R 交偶数次，所以任选一个点的颜色可唯一补齐一周。

若未触及点先进入一个已部分触及的圈，该圈沿 J 绕行便已全部触及，故属于第一类。每点至多一条规定出边，沿树枝倒推不会产生额外选择。最后一类每圈有一个自由位，选择数恰等于 $J\setminus U$ 中不变子集数。相乘即得。

取 $A=\{2\}$、$J=E$，若有 $c_n$ 只完整圈，任何相容异色模式恰有 $2^{n+c_n}$ 份原像。先固定偶边模式，按偶数由小到大还原颜色，仍有 $3n$ 个奇位自由。余下 $2n$ 条奇边给仿射二元方程，取全同色模式求核大小可知其系数秩为 $2n-c_n$。仍只预涂 $A=\{2\}$，改取部分边 $J\subseteq E$ 时，全部模式等概率恰在 J 没有完整圈时成立。另取 $J=R=E$，给出全异色着色恰在完整圈全为偶长时存在。把这个着色逐位加到任一着色上会把所有异色指示取补。反之若 $H(n,r)=H(n,m-r)$ 恒成立，$H(n,0)>0$ 即保证 $H(n,m)>0$。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → Finset ℕ := fun n => Finset.Icc 3 (6 * n + 2); let E : ℕ → Finset ℕ := fun n => (V n).filter (fun x => T x ≤ 6 * n + 2); ∀ (n : ℕ) (J R A F : Finset ℕ), J ⊆ E n → R ⊆ J → 2 ∈ A → A ⊆ insert 2 (V n) → F ⊆ A → 2 ∉ F →
    let P : ℕ → ℕ → Prop := fun a i => a ∈ A ∧ ∀ t : ℕ, t < i → T^[t] a ∈ J
    let c : ℕ → ℕ → ℕ := fun a i => ((if a ∈ F then 1 else 0) + ((Finset.range i).filter (fun t => T^[t] a ∈ R)).card) % 2
    let U := (V n).filter (fun x => ∃ a i : ℕ, P a i ∧ T^[i] a = x)
    let G : Prop := (∀ S : Finset ℕ, S ⊆ J → S.image T = S → Even (S ∩ R).card) ∧
      (∀ a b i j : ℕ, P a i → P b j → T^[i] a = T^[j] b → c a i = c b j)
    let L := ((V n).powerset.filter (fun s => s ∩ A = F ∧ J.filter (fun x => ¬ (x ∈ s ↔ T x ∈ s)) = R)).card
    L = if G then 2 ^ ((V n) \ (J ∪ U)).card * (((J \ U).powerset.filter (fun S => S.image T = S)).card) else 0)
~~~

</details>

## trace-peak-clocks

**相邻两次加权着色和读出峰值与两种周期**　等价定理　[L-collatz-trace-peak-clocks](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-trace-peak-clocks)

在正整数上，快捷步 T 使偶数减半，将奇数 x 送到 (3x+1)/2。设 Vₙ={3,…,6n+2}，Eₙ={x∈Vₙ | T(x)≤6n+2}。给 Vₙ 的点任意黑白着色，2 固定白色。称 x∈Eₙ 和 T(x) 颜色不同时边 x 异色。每个着色的权重为 3 的异色偶源数次幂乘 2 的异色奇源数次幂，W(n) 为总权重。对 n≥0 令 M=6n+8，G=W(n+1)/(1152W(n))−1。证明 G=0 当且仅当 M 不是以自身为峰值的周期点。对每个整数 d&gt;0、0≤k≤d，证明 G=(−1)ᵈ/(2^(d−k)3ᵏ) 当且仅当 M 是这样的峰，最短周期为 d，按一周从第 0 步起的 d 个输入中恰有 k 个奇数。

<details><summary>English statement and starting points</summary>

On positive integers let T halve even x and send odd x to (3x+1)/2. Write Vₙ={3,…,6n+2}, Eₙ={x∈Vₙ | T(x)≤6n+2}. Color Vₙ black or white and fix 2 as white. Edge x∈Eₙ disagrees if x and T(x) have different colors. Weight each coloring by 3 raised to the number of disagreeing even sources times 2 raised to the number of disagreeing odd sources. Let W(n) be the total weight. For n≥0 put M=6n+8 and G=W(n+1)/(1152 W(n))−1. Prove that G=0 exactly when M is not a periodic point maximal on its cycle. For integers d&gt;0 and 0≤k≤d, prove that G=(−1)ᵈ/(2^(d−k)3ᵏ) exactly when M is such a maximum, the minimal period is d, and k of the first d inputs starting at time zero are odd.

Use signs for colors and expand each edge weight into a constant and a product of endpoint signs. Identify what can enter at the next cutoff, then use prime factorization to separate the two step counts. Prove both directions, including the case where M is periodic but below a larger peak. Account for the sign and 1152. This compresses an entire color table into one integer per cutoff. It gives no efficient bound on the work of computing those integers.

</details>

**如何着手**　先将颜色写成符号，把两种边权各分成常数项与端点符号乘积项。在相邻截断之间检查哪些圈可以加入，再用不同素因子区分奇偶步数。要求两个方向都成立，特别要排除 M 虽周期却位于更大峰下面的情形，并验证 1152 和符号。该式把整张颜色计数表压到一个整数，能按峰读取两种周期。逐层重建的成本没有由此得到有效上界。

**纸面推导**

把白黑记作 $\sigma=1,-1$，固定 $\sigma_2=1$。边 x 同色时权重为 1，异色时权重为 $w_x$，可以写成
$$
 \frac{1+w_x}{2}\left(1+\frac{1-w_x}{1+w_x}\sigma_x\sigma_{Tx}\right).
$$
展开乘积后对自由颜色均匀取平均。若选择了乘积项的边集为 S，平均非零要求各自由点出现偶数次。每个选中源已出现一次，至少还要有一条选中入边。总共恰有 $|S|$ 条入边，故各收一条，其余点包括 2 均收不到。这正是 $T(S)=S$，此时平均为 1。

偶源和奇源的系数依次为 $-1/2,-1/3$。每圈可独立选或不选，长度 d、奇重 k 的圈给因子 $1+(-1)^d/(2^{d-k}3^k)$。常数因子为
$$
2^{6n}2^{3n}(3/2)^{2n}=1152^n .
$$
每个因子均正，空图总权重为 1。

非平凡圈的最大值是偶数，否则下一步更大。最大值的圈内前驱只能是奇数，因此峰模 3 余 2，合得模 6 余 2。截断从 $6n+2$ 移到 $6n+8$ 时，新完整圈只能以 M 为峰，且确定性使这样的圈至多一只。M 在一只峰更高的圈上不产生增量。相邻相除，旧因子全部抵消，得到题中两种情形。若两个非零候选值相等，对绝对值的分母作唯一分解，$d-k$ 与 k 都相同，故 d 也相同。这就给出逆向识别。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → Finset ℕ := fun n => Finset.Icc 3 (6 * n + 2); let E : ℕ → Finset ℕ := fun n => (V n).filter (fun x => T x ≤ 6 * n + 2); let W : ℕ → ℕ := fun n => ∑ s ∈ (V n).powerset, ∏ x ∈ E n, (if (x ∈ s ↔ T x ∈ s) then 1 else if x % 2 = 0 then 3 else 2); ∀ n : ℕ,
    let M := 6 * n + 8
    let P : ℕ → Prop := fun d => 0 < d ∧ T^[d] M = M ∧ ∀ i : ℕ, i < d → T^[i] M ≤ M
    let G : ℝ := (W (n+1) : ℝ) / (1152 * (W n : ℝ)) - 1
    (G = 0 ↔ ¬ ∃ d : ℕ, P d) ∧
    (∀ d k : ℕ, 0 < d → k ≤ d →
        (G = (-1 : ℝ)^d / (2^(d-k) * 3^k) ↔
         (P d ∧ (∀ j : ℕ, 0 < j → j < d → T^[j] M ≠ M) ∧
          ((Finset.range d).filter (fun i => T^[i] M % 2 = 1)).card = k))))
~~~

</details>

## trace-bulk-limit

**中带极限的绝对收敛乘积**　数学推导　[L-collatz-trace-bulk-limit](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-trace-bulk-limit)

在正整数上，快捷步 T 使偶数减半，将奇数 x 送到 (3x+1)/2。设 Vₙ={3,…,6n+2}，Eₙ={x∈Vₙ | T(x)≤6n+2}。给 Vₙ 的点任意黑白着色，2 固定白色。称 x∈Eₙ 和 T(x) 颜色不同时边 x 异色。H(n,r) 数恰有 r 条异色边的着色，B(n,r)=2ⁿ·binom(5n,r)。令 Zₙ(z) 为对所有 S⊆Eₙ 且 T(S)=S 求和 z^|S|，空集贡献 1。给定自然数列 rₙ，对所有 n≥0 有 5n≤4rₙ≤15n 且 rₙ/(5n) 在 n 趋于无穷时趋于实数 p。证明 Zₙ(|1−2p|) 收敛到有限值，并且 Zₙ(1−2p) 与 H(n,rₙ)/B(n,rₙ) 收敛到同一个有限值。

<details><summary>English statement and starting points</summary>

On positive integers let T halve even x and send odd x to (3x+1)/2. Write Vₙ={3,…,6n+2}, Eₙ={x∈Vₙ | T(x)≤6n+2}. Color Vₙ black or white and fix 2 as white. Edge x∈Eₙ disagrees if x and T(x) have different colors. Let H(n,r) count colorings with r disagreements and set B(n,r)=2ⁿ binom(5n,r). Let Zₙ(z) be the sum of z^|S| over S⊆Eₙ with T(S)=S, counting the empty set as 1. For every sequence of integers rₙ≥0 with 5n≤4rₙ≤15n for all n≥0 and rₙ/(5n) tending to a real p as n tends to infinity, prove that Zₙ(|1−2p|) has a finite limit and that Zₙ(1−2p) and H(n,rₙ)/B(n,rₙ) have the same finite limit.

First analyze products in sampling without replacement at fixed order. Seek a uniform geometric majorant with base slightly above 1/2. Use cycle multipliers to constrain the weight of a parity word of length d. Show absolute convergence and identify both limits, especially for p&gt;1/2 where fixed-order convergence alone is insufficient. This reads weighted cycle data but gives no uniform tail bound near zero disagreement. The first limit must also be finite.

</details>

**如何着手**　可先在固定阶数上推无放回抽样的乘积期望，再寻找一个略大于 1/2 的统一几何控制。对长 d 的周期奇偶字，用圈上各步倍率的乘积限制奇重，检验该几何控制能否对全部圈求和。须交付绝对收敛和同一极限，尤其 p&gt;1/2 时不能只逐项取极限。结果能读出非平凡圈的带权信息。它没有给异色比例趋零时的尾部控制，第一项极限也须有限。

**纸面推导**

取 $\beta=501/1000$。用共同计算第二项，所有充分大 n 和全部所需 a 都满足 $|k_a|\le\beta^a$。固定 a 时，由三项递推除以 m 归纳得 $k_a\to(1-2p)^a$。

现在在所有非平凡圈上建立可求和的控制。长 d 的圈有 w 个奇输入，每个至少为 3。将一周的 $2T(x)/x$ 相乘得 $2^d\le(10/3)^w$。因 $(10/3)^4<2^7$，有 $7w>4d$。每个这样的字给权 $(4/7)^w(3/7)^{d-w}$，其值至少 $\lambda^d$，其中 $\lambda^7=4^4 3^3/7^7$。全部字权和为 1。一个字至多给一个返回起点，因为仿射斜率 $3^w/2^d$ 不会是 1。故长 d 的本原圈至多 $\lambda^{-d}$ 只，整数幂比较给出 $\lambda>\beta$。

于是 $\sum_C\beta^{|C|}\le\sum_{d\ge1}(\beta/\lambda)^d<\infty$，遍历全部非平凡圈。所有有限圈并 S 上的 $\sum_S\beta^{|S|}$ 是有限乘积的递增极限，至多为 $\exp(\sum_C\beta^{|C|})$。未出现在第 n 个截断的项记为零，每个固定 S 终会入表。由可数支配收敛，三个极限都存在，后两个同为
$$
 \sum_S (1-2p)^{|S|}=\prod_C(1+(1-2p)^{|C|}).
$$
第一项极限为取绝对值后的相应级数。这里用的是所有有限圈并，不需要预设圈族有限。

**中带的一致界（trace-central-band）。** 若中带内的 $H(n,r)/B(n,r)$ 无界，可令 $n$ 严格递增并使比值趋于无穷。取子列使 $r/(5n)$ 收敛于 $p\in[1/4,3/4]$，在缺失的正整数下标处取中带内最接近 $5np$ 的整数，令 $r_0=0$。这就得到满足本题假设的全序列，与有限极限矛盾。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → Finset ℕ := fun n => Finset.Icc 3 (6 * n + 2); let E : ℕ → Finset ℕ := fun n => (V n).filter (fun x => T x ≤ 6 * n + 2); let h : ℕ → Finset ℕ → ℕ := fun n s => ((E n).filter (fun x => ¬ (x ∈ s ↔ T x ∈ s))).card; let H : ℕ → ℕ → ℕ := fun n r => ((V n).powerset.filter (fun s => h n s = r)).card; let B : ℕ → ℕ → ℕ := fun n r => 2 ^ n * Nat.choose (5 * n) r; let I : ℕ → Finset (Finset ℕ) := fun n => (E n).powerset.filter (fun s => s.image T = s); let Z : ℕ → ℝ → ℝ := fun n z => ∑ s ∈ I n, z ^ s.card; ∀ (r : ℕ → ℕ) (p : ℝ), (∀ n : ℕ, 5*n ≤ 4*r n ∧ 4*r n ≤ 15*n) →
      Filter.Tendsto (fun n => (r n : ℝ) / (5 * (n : ℝ))) Filter.atTop (nhds p) →
      ∃ a b : ℝ,
        Filter.Tendsto (fun n => Z n (abs (1 - 2*p))) Filter.atTop (nhds a) ∧
        Filter.Tendsto (fun n => Z n (1 - 2*p)) Filter.atTop (nhds b) ∧
        Filter.Tendsto (fun n => (H n (r n) : ℝ) / (B n (r n) : ℝ)) Filter.atTop (nhds b))
~~~

</details>

## trace-dyadic-mass

**用一行异色计数判定圈长倒幂和的收敛**　等价定理　[L-collatz-trace-dyadic-mass](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-trace-dyadic-mass)

在正整数上，快捷步 T 使偶数减半，将奇数 x 送到 (3x+1)/2。设 Vₙ={3,…,6n+2}，Eₙ={x∈Vₙ | T(x)≤6n+2}。给 Vₙ 的点任意黑白着色，2 固定白色。称 x∈Eₙ 和 T(x) 颜色不同时边 x 异色。H(n,r) 数恰有 r 条异色边的着色，B(n,r)=2ⁿ·binom(5n,r)。一只完整圈为 Eₙ 内满足 T(S)=S 的极小非空子集 S。任取实数 s&gt;0，证明以下两项等价。其一，对所有 n≥0，按各只完整圈求和 |S|^(−s) 有统一上界。其二，对每个整数 N≥0 取 n=2^(N+2)，rⱼ=5·2^(N−j)，把 2^(−sj)·ln(1+H(n,rⱼ)/B(n,rⱼ)) 从 j=0 加到 N，所得和有不依赖 N 的上界。

<details><summary>English statement and starting points</summary>

On positive integers let T halve even x and send odd x to (3x+1)/2. Write Vₙ={3,…,6n+2}, Eₙ={x∈Vₙ | T(x)≤6n+2}. Color Vₙ black or white and fix 2 as white. Edge x∈Eₙ disagrees if x and T(x) have different colors. Let H(n,r) count colorings with r disagreements and set B(n,r)=2ⁿ binom(5n,r). A complete cycle is an inclusion-minimal nonempty S⊆Eₙ with T(S)=S. For each real s&gt;0 prove the equivalence of the following bounds. First, the sum of |S|^(−s) over all complete cycles is bounded uniformly in n≥0. Second, for each integer N≥0 set n=2^(N+2) and rⱼ=5·2^(N−j). The sum of 2^(−sj) ln(1+H(n,rⱼ)/B(n,rⱼ)) for j=0,…,N is bounded uniformly in N.

Use the low-disagreement comparison with the invariant-set generating function. Take logs of its cycle factors and split the sum when 2 to the power j first reaches the cycle length. Control the earlier terms by exponential decay and the later terms by a geometric sum. For the converse, explain how one row covers any fixed finite family. Both directions must retain multiplicities. Convergence allows infinitely many sparse cycles. All levels must use one cutoff per row.

</details>

**如何着手**　已知小比例异色层可由不变集生成函数从两侧控制。先把乘积的对数按完整圈拆开，再以 2 的幂第一次达到圈长的位置为界，将此前的指数衰减与此后的几何尾分别求和。逆向须说明同一行如何为任一固定有限圈族支付全部质量。交付两个方向，按圈而非不同长度计数。倒幂和收敛仍允许无穷多只稀疏圈，不能当作周期点有界。各级对应同一截断。

**纸面推导**

非空不变集是圈的并，按包含关系极小就恰是一只圈。取 $n=2^{N+2}$，层比例 $p_j=2^{-j-2}$。充分大 N 时，共同计算的第一项同时给出
$$
 \sum_C\log(1+(1-3p_j)^{d_C})
 \le\log(1+H/B)
 \le\log 2+\sum_C(1-2p_j)^{d_C}
$$
其中 $d_C$ 是圈长，按本图全部完整圈求和。右边利用 $Z_n\ge1$ 和 $\log(1+x)\le x$。

对长度 d 取最小非负 h 使 $2^h\ge d$。右边单圈的总费用至多
$$
 \sum_{j\ge0}2^{-sj}\exp(-d/2^{j+1})
 \le 2^{-sh}\left((1-2^{-s})^{-1}+\sum_{l\ge1}2^{sl}\exp(-2^{l-2})\right).
$$
其中 $j<h$ 时取 $l=h-j$ 并用 $d>2^{h-1}$。括号内的和由比值判别收敛，$2^{-sh}\le d^{-s}$。常数项按几何级数求和，余下有限多小 N 各有有限值。因此第一项一致有界推出第二项。

反向固定任意 n₀ 下的所有完整圈。取 N 足够大，使新图包含它们且各圈对应的 h 均不超过 N。对每圈只取下界中的第 h 项。由 Bernoulli 不等式，
$$
 (1-3p_h)^d\ge1-3dp_h\ge1/4,\qquad
 2^{-sh}\ge 2^{-s}d^{-s}.
$$
即使几只圈用同一个 h，它们也在对数展开中分别出现。故整行加权和至少为 $2^{-s}\log(5/4)$ 乘原图的圈长倒幂和。原图任意，得反向一致界。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → Finset ℕ := fun n => Finset.Icc 3 (6 * n + 2); let E : ℕ → Finset ℕ := fun n => (V n).filter (fun x => T x ≤ 6 * n + 2); let h : ℕ → Finset ℕ → ℕ := fun n s => ((E n).filter (fun x => ¬ (x ∈ s ↔ T x ∈ s))).card; let H : ℕ → ℕ → ℕ := fun n r => ((V n).powerset.filter (fun s => h n s = r)).card; let B : ℕ → ℕ → ℕ := fun n r => 2 ^ n * Nat.choose (5 * n) r; let I : ℕ → Finset (Finset ℕ) := fun n => (E n).powerset.filter (fun s => s.image T = s); let C : ℕ → Finset (Finset ℕ) := fun n => (I n).filter (fun s => s.Nonempty ∧ ∀ t ∈ I n, t.Nonempty → t ⊆ s → t = s); ∀ s : ℝ, 0 < s →
     ((∃ A : ℝ, ∀ n : ℕ, (∑ S ∈ C n, (S.card : ℝ) ^ (-s)) ≤ A) ↔
      (∃ D : ℝ, ∀ N : ℕ,
       let n := 2 ^ (N + 2)
       (∑ j ∈ Finset.range (N+1),
         let r := 5 * 2 ^ (N-j)
         ((2 : ℝ) ^ (-s)) ^ j * Real.log (1 + (H n r : ℝ) / (B n r : ℝ))) ≤ D)))
~~~

</details>

## trace-signed-deletion

**随机边符号下删边行列式的平方和**　数学推导　[L-collatz-trace-signed-deletion](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-trace-signed-deletion)

在正整数上，快捷步 T 使偶数减半，将奇数 x 送到 (3x+1)/2。设 Vₙ={3,…,6n+2}，Eₙ={x∈Vₙ | T(x)≤6n+2}。任取 n≥0、0≤r≤5n、实数 z。对 R,A⊆Eₙ、|R|=r，定义 Vₙ 上的矩阵 M。若 x∉R 且 T(x)=y，则 M(x,y) 在 x∈A 时为 −z，否则为 z。其余格为零。证明对全部这样的 R,A 求和 det(1−M)²，恰等于 2^(5n) 乘对所有 S⊆Eₙ、T(S)=S 求和 binom(5n−|S|,r)·z^(2|S|)。空矩阵行列式为 1。删掉的源也可属于 A。

<details><summary>English statement and starting points</summary>

On positive integers let T halve even x and send odd x to (3x+1)/2. Write Vₙ={3,…,6n+2}, Eₙ={x∈Vₙ | T(x)≤6n+2}. Fix n≥0, 0≤r≤5n and real z. For R,A⊆Eₙ with |R|=r let M be the matrix on Vₙ with entry −z if x∉R, T(x)=y and x∈A, entry z if x∉R, T(x)=y and x∉A, and zero elsewhere. Prove that the sum of det(1−M)² over these R,A equals 2^(5n) times the sum of binom(5n−|S|,r) z^(2|S|) over S⊆Eₙ with T(S)=S. Use determinant 1 in size zero. Deleted sources may belong to A.

Expand the determinant by selecting matrix rows. Determine which selections are possible, square, sum over signs, and count allowed deletion sets for each surviving term. Prove the exact factor for every real z. The edge from 4 to 2 has no destination column but still affects the number of signs and deletion choices. The identity measures intact cycles under deletions without supplying a uniform bound over cutoffs. Include the empty matrix.

</details>

**如何着手**　可从部分置换展开入手。检查哪些行可以同时选矩阵项，平方后再对所有符号求和，最后统计每个幸存项容许的删边集合。要求精确常数和对任意实数 z 成立。4 到 2 的边在矩阵中没有列，却仍影响删边数和符号总数。把它删去会得到不同的式子。该恒等式可用来比较删边后完整圈的总量，无法判断所有截断下的统一界。空矩阵也须覆盖。

**纸面推导**

令 $\sigma_x$ 在 $x\in A$ 时为负一，否则为一。按每行选单位行或选 $-M$ 的对应行展开。若选择后者的行集为 S，其余行已占用自己的列。要有非零贡献，必须 $S\subseteq E\setminus R$ 且 T 把 S 置换到自己。反过来每个这种 S 有且只有一个置换项，表达式是
$$
 \epsilon_S z^{|S|}\prod_{x\in S}\sigma_x,\qquad
 \epsilon_S=(-1)^{|S|}\operatorname{sgn}(T|_S).
$$
这一展开对 $z=0$ 也成立。平方后若两行集不同，取对称差中一源翻转符号，交叉项成对抵消。相同行集的项与符号无关，合计 $2^{5n}z^{2|S|}$。给定 S，有 $\binom{5n-|S|}r$ 个不相交的 R，求和即得。空矩阵也只有一个空选择。

取 $r=0$ 并平均，便得 $Z_n(z^2)$。若 P 为未赋号且未删边的截断邻接矩阵，每圈给行列式 $\det(1-zP)$ 一个因子 $1-z^d$，所以在有理函数域中 $\det(1-z^2P)/\det(1-zP)=Z_n(z)$。固定删法并取 $z=1$ 时，核维度是符号乘积为正的幸存圈数，每圈上任选一值，树枝倒推，去往域外的链只能为零。若有 c 只幸存圈，独立符号给二项分布 $(c,1/2)$。只删行而不变号时，均匀删 r 行的平均核维度为 $\sum_C \binom{m-|C|}r/\binom mr$，因为每只圈存活恰要求避开它全部的行。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → Finset ℕ := fun n => Finset.Icc 3 (6 * n + 2); let E : ℕ → Finset ℕ := fun n => (V n).filter (fun x => T x ≤ 6 * n + 2); let I : ℕ → Finset (Finset ℕ) := fun n => (E n).powerset.filter (fun s => s.image T = s); ∀ n r : ℕ, r ≤ 5*n → ∀ z : ℝ,
    let M : Finset ℕ → Finset ℕ → Matrix (Fin (6*n)) (Fin (6*n)) ℝ :=
      fun R A i j => if i.val + 3 ∉ R ∧ T (i.val + 3) = j.val + 3 then
       (if i.val + 3 ∈ A then -z else z) else 0
    (∑ R ∈ (E n).powersetCard r, ∑ A ∈ (E n).powerset,
        (Matrix.det (1 - M R A))^2) =
      (2 : ℝ) ^ (5*n) * ∑ S ∈ I n, (Nat.choose (5*n-S.card) r : ℝ) * z^(2*S.card))
~~~

</details>

## trace-gram-certificate

**一个无穷秩判据的短方阵证书**　数学推导　[L-collatz-trace-gram-certificate](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-trace-gram-certificate)

在正整数上，快捷步 T 使偶数减半，将奇数 x 送到 (3x+1)/2。设 Vₙ={3,…,6n+2}，Eₙ={x∈Vₙ | T(x)≤6n+2}。完整圈指 Eₙ 内满足 T(S)=S 的极小非空子集 S。对 d≥1，q(d) 数满足 Tᵈx=x 且前 d 个输入都在 Vₙ 的整数 x。设 M 为 5n 阶复矩阵，其 i,j 格是 q(i+j+1)，行列从 0 起。证明对每个 n≥0，M 的秩恰为满足某只完整圈 S 上 z^|S|=1 的不同复数 z 的个数，且至少是任一完整圈的长度。无圈时秩为零。

<details><summary>English statement and starting points</summary>

On positive integers let T halve even x and send odd x to (3x+1)/2. Write Vₙ={3,…,6n+2}, Eₙ={x∈Vₙ | T(x)≤6n+2}. A complete cycle is an inclusion-minimal nonempty S⊆Eₙ with T(S)=S. For d≥1 let q(d) count integers x with Tᵈx=x and all d inputs in Vₙ. Form the complex matrix M of size 5n with entries q(i+j+1), indexed from zero. For each n≥0 prove that its rank equals the number of distinct complex numbers z satisfying z^|S|=1 for some complete cycle S and is at least the length of each such cycle. The rank is zero without cycles.

Write a single cycle contribution as a sum of powers of roots of unity. Combine coinciding roots and track the factor from the first positive date. Prove the rank formula and length bound without counting a repeated frequency twice or assuming positivity of the matrix. A uniform rank bound would bound all periods. Computing each finite rank separately does not supply such a bound. Without cycles all readings vanish.

</details>

**如何着手**　先求单圈对 q(d) 的贡献，再将整除指示改写成单位根的幂和。相同根的系数要合并，检查第一个正日期带来的因子是否影响可逆性。交付精确秩和长度下界，不能把重数直接相加或未经证明就假定矩阵正定。结论能把各截断的统一秩界转成统一周期长度界，但即使求出了每张有限矩阵的秩也没有证明它们一致有界。无圈时所有读数都为零。

**纸面推导**

完整圈互不相交，圈长之和至多为 $|E_n|=5n$。若起点在 d 步后回返，且前 d 个输入均在 V，则最短周期整除 d 并且整圈留在 V。长 h 的圈贡献 $h\,1_{h\mid d}=\sum_{\xi^h=1}\xi^d$，等式由等比级数得到。

设共有 u 个不同的根，$\xi$ 的重数 $a_\xi$ 为含有这个根的圈数。若 $u=0$，矩阵为零。否则 $u\le5n$，令 $W_{i,\xi}=\xi^i$，则
$$
 M=W\operatorname{diag}(a_\xi\xi)W^{\mathsf T}.
$$
上方 u 行组成的方阵是 Vandermonde 矩阵，其行列式为互异根之差的乘积，非零。中间对角元也非零。因此 M 左上 u 阶子阵可逆，而分解给出秩至多 u。每只长 h 的圈有 h 个不同复根，得下界。

若所有 n 共用一个秩上界，则全部本原长度有界。对每个固定长度 d 和奇偶字，展开 $2^d T^d x=3^w x+B$，其中 w 是奇重、B 只依赖于字。因 $2^d\ne3^w$，每字最多一个回返起点。有限种长度只给有限多个点，连同平凡圈就得到 $F_3$。反向若 $F_3$ 成立，秩至多为总周期点数。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → Finset ℕ := fun n => Finset.Icc 3 (6 * n + 2); let E : ℕ → Finset ℕ := fun n => (V n).filter (fun x => T x ≤ 6 * n + 2); let I : ℕ → Finset (Finset ℕ) := fun n => (E n).powerset.filter (fun s => s.image T = s); let C : ℕ → Finset (Finset ℕ) := fun n => (I n).filter (fun s => s.Nonempty ∧ ∀ t ∈ I n, t.Nonempty → t ⊆ s → t = s); let q : ℕ → ℕ → ℕ := fun n d => ((V n).filter (fun x => T^[d] x = x ∧ ∀ i : ℕ, i < d → T^[i] x ∈ V n)).card; ∀ n : ℕ,
    let M : Matrix (Fin (5*n)) (Fin (5*n)) ℂ := fun i j => (q n (i.val+j.val+1) : ℂ)
    let U : Set ℂ := {z | ∃ S ∈ C n, z^S.card = 1}
    Matrix.rank M = U.ncard ∧ (∀ S ∈ C n, S.card ≤ Matrix.rank M))
~~~

</details>

## trace-clock-inversion

**只给有限批日期的合计迹何时能恢复所有圈长重数**　等价定理　[L-collatz-trace-clock-inversion](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-trace-clock-inversion)

在正整数上，快捷步 T 使偶数减半，将奇数 x 送到 (3x+1)/2。设 Vₙ={3,…,6n+2}，Eₙ={x∈Vₙ | T(x)≤6n+2}。取 n≥0、m=5n。b\_d 数大小为 d 的极小非空不变子集 U⊆Eₙ，其中不变指 T(U)=U。q(k) 数满足 Tᵏx=x 且前 k 个输入均在 Vₙ 的 x。任取有限正整数集 S，每个 t∈S 有正实权 w\_t。对 j=1,…,m 给出方程 ∑ₜ w\_t ∑\_{1≤d≤m,d∣jt} d c\_d=∑ₜ w\_t q(jt)，外和均遍历 S。证明每个实数解都满足 c\_d=b\_d（1≤d≤m）当且仅当每个 1≤d≤m 都至少与一个 t∈S 互素。

<details><summary>English statement and starting points</summary>

On positive integers let T halve even x and send odd x to (3x+1)/2. Write Vₙ={3,…,6n+2}, Eₙ={x∈Vₙ | T(x)≤6n+2}. Set n≥0 and m=5n. Let b\_d count inclusion-minimal nonempty invariant U⊆Eₙ of size d, where T(U)=U. Let q(k) count x satisfying Tᵏx=x with all k inputs in Vₙ. Give each element t of a finite set S of positive integers a positive real weight w\_t. For j=1,…,m consider ∑ₜ w\_t ∑\_{1≤d≤m,d∣jt} d c\_d=∑ₜ w\_t q(jt), with both outer sums over S. Prove that every real solution satisfies c\_d=b\_d for d=1,…,m if and only if each such d is coprime to at least one element of S.

Decompose the true trace by least periods and rewrite d∣jt as a divisibility test on j. Group by the new divisor and inspect the diagonals of two triangular matrices. Prove both directions, giving a second real solution when coprime coverage fails. It need not be nonnegative or describe another integer graph. The result permits late square dates and aggregates alone, without passing from a limiting mean to an exact count.

</details>

**如何着手**　先把真实回返迹按最短周期拆开，再把每个条件 d∣jt 写成关于 j 的整除测试。按测试中的除数分组，检验两个有限矩阵各自的三角方向和对角元。须交付两个方向，包括互素覆盖失败时确有第二个实解。该实解未必非负或来自另一张整数图。这个判据可用于选择很晚的平方日期，只读合计数，避免把渐近均值误认为精确反演。

**纸面推导**

每只完整圈长度至多 m，长 d 的圈对 $q(jt)$ 贡献 $d\,1_{d\mid jt}$。因此 b 总是一个解。若 $m=0$，条件和所求唯一性都为空。以下令 $m>0$，仅看坐标 $1,\ldots,m$。

对给定 t 和 d，$d\mid jt$ 等价于 $h\mid j$，其中 $h=d/\gcd(d,t)$。令
$$
 L_{j,h}=1_{h\mid j},\qquad
 U_{h,d}=d\sum_{\substack{t\in S\\d/\gcd(d,t)=h}}w_t .
$$
原系数矩阵为 $LU$。L 是对角全 1 的下三角矩阵。U 是上三角矩阵，对角元为 $d\sum_{(d,t)=1}w_t$，严格正恰在有互素代表时成立。于是覆盖全部 d 时矩阵可逆，b 是唯一解。若某个 d 未被覆盖，则矩阵行列式为零，存在非零实核向量 v，$b+v$ 是另一解。这个方向没有把 v 误当整数周期数据。

例如取任意 m 个连续正整数的平方为 S。对每个 $d\le m$，平方前必有一个整数模 d 余 1，故可以把所有日期任意向后移动再平方。相反，若 $m\ge2$ 且只取偶数 t，长 2 的一列将恰为长 1 列的两倍。若要求读数来自另一组真实圈，单靠此线性相关尚不能构造实例。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → Finset ℕ := fun n => Finset.Icc 3 (6 * n + 2); let E : ℕ → Finset ℕ := fun n => (V n).filter (fun x => T x ≤ 6 * n + 2); let I : ℕ → Finset (Finset ℕ) := fun n => (E n).powerset.filter (fun s => s.image T = s); let C : ℕ → Finset (Finset ℕ) := fun n => (I n).filter (fun s => s.Nonempty ∧ ∀ t ∈ I n, t.Nonempty → t ⊆ s → t = s); let q : ℕ → ℕ → ℕ := fun n d => ((V n).filter (fun x => T^[d] x = x ∧ ∀ i : ℕ, i < d → T^[i] x ∈ V n)).card; ∀ (n : ℕ) (S : Finset ℕ) (w : ℕ → ℝ), (∀ t ∈ S, 0 < t ∧ 0 < w t) →
    let D := Finset.Icc 1 (5*n)
    let b : ℕ → ℕ := fun d => ((C n).filter (fun U => U.card = d)).card
    ((∀ c : ℕ → ℝ,
      (∀ j ∈ D, (∑ t ∈ S, w t * ∑ d ∈ D, (if d ∣ j*t then (d : ℝ) * c d else 0)) =
                ∑ t ∈ S, w t * (q n (j*t) : ℝ)) →
      (∀ d ∈ D, c d = (b d : ℝ))) ↔
     (∀ d ∈ D, ∃ t ∈ S, Nat.Coprime d t)))
~~~

</details>

## trace-moving-tolerance

**异色比例逼近两端时的条件增长界**　条件定理　[L-collatz-trace-moving-tolerance](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-trace-moving-tolerance)

在正整数上，快捷步 T 使偶数减半，将奇数 x 送到 (3x+1)/2。设 Vₙ={3,…,6n+2}，Eₙ={x∈Vₙ | T(x)≤6n+2}。给 Vₙ 的点任意黑白着色，2 固定白色。称 x∈Eₙ 和 T(x) 颜色不同时边 x 异色。H(n,r) 数恰有 r 条异色边的着色，B(n,r)=2ⁿ·binom(5n,r)。给定正实数 a、ν，假定对所有正整数 d、w，只要 d ln 2&gt;w ln 3，就有 d ln 2−w ln 3≥a w^(−ν)。对整数 0&lt;r&lt;5n 写 p=min(r,5n−r)/(5n)。证明对每个 ε&gt;0 都存在实常数 C，使所有这样的 n,r 同时满足 ln(1+H(n,r)/B(n,r))≤C+εp^(−19ν/20)。

<details><summary>English statement and starting points</summary>

On positive integers let T halve even x and send odd x to (3x+1)/2. Write Vₙ={3,…,6n+2}, Eₙ={x∈Vₙ | T(x)≤6n+2}. Color Vₙ black or white and fix 2 as white. Edge x∈Eₙ disagrees if x and T(x) have different colors. Let H(n,r) count colorings with r disagreements and set B(n,r)=2ⁿ binom(5n,r). Fix positive real numbers a and ν. Assume that d ln 2−w ln 3≥a w^(−ν) whenever d,w are positive integers and d ln 2&gt;w ln 3. For integers 0&lt;r&lt;5n write p=min(r,5n−r)/(5n). Prove that for every ε&gt;0 some real C satisfies ln(1+H(n,r)/B(n,r))≤C+εp^(−19ν/20) simultaneously for all such n,r.

Use the cycle drift moment of order 19/20 and the assumed lower bound to sum negative powers of period lengths. Relate the sampling kernels at opposite ends by sign reversal, then sum over cycles. The coefficient ε must be arbitrarily small. This also covers every fixed interior interval of proportions. It neither verifies the assumed lower bound nor forces bounded normalized counts as p tends to zero. Both endpoints are excluded.

</details>

**如何着手**　用已证的漂移 19/20 次幂和与题给的单侧下界，先求周期长度倒幂和。再把靠近两端的抽样乘积核按符号互补处理，取绝对值后对全部圈求和。交付须给任意小的 ε，固定一条大常数界仍有差距。该式也覆盖任意固定的内部比例区间。它没有验证对数下界，且当 p 逼近零时仍容许异色层的归一化计数无界。两个端点本身不在题内。

**纸面推导**

先重述所需漂移和论证。写 $\rho=(1+\sqrt3)/\sqrt2$，则 $\rho^{20}=(2+\sqrt3)^{10}<2^{19}$，例如代入 $\sqrt3<17321/10000$ 即可核算。记 $P_t$ 为 $2^t$ 以内正周期点数。对 t 步中有 w 个奇输入的 x，逐步归纳得
$$
 2^tT^t x\le 3^w (x+2^t-1).
$$
偶步不增加截距，奇步将旧截距乘三再加 $2^t$，故归纳成立。对 $x\le2^t$，若 $4\cdot3^w\le 2^t$，末值小于 $2^{t-1}$。由共同计算中的单射，这些周期点至多 $P_{t-1}$ 个。其余起点每个奇偶字至多出现一次，且每字满足 $(\sqrt3)^w>(\sqrt2)^t/2$。用二项式求和得 $P_t\le P_{t-1}+2\rho^t$，所以 $P_t=O(\rho^t)$。按 $2^{t-1}<x\le2^t$ 求和，全部周期点的 $x^{-19/20}$ 之和有限。

长 d、奇重 w 的圈至少有一个奇输入。逐步相乘并取对数，得
$$
 0<a w^{-\nu}\le d\ln2-w\ln3
 =\sum_{\text{奇输入 }x}\ln(1+1/(3x)).
$$
将两侧取 $19/20$ 次幂，利用该次幂的次可加性、$\ln(1+u)\le u$、$w\le d$ 和圈互不相交，得到
$$
 \sum_C d_C^{-s}<\infty,\qquad s=19\nu/20.
$$
这里按圈计重。以上给出了已证 peak-points 与 ridge-moment 在此处所用的部分。

当 $p\ge 1/4$，由中带绝对收敛估计，$H/B$ 一致有界。若 $0<p\le1/4$，把所有抽样符号取反会把 $k_j$ 乘以 $(-1)^j$。故两端都能用小比例估计的绝对值上界。对充分大 n 有
$$
 \log(1+H/B)\le\log 2+\sum_C \exp(-2p d_C).
$$
令 $M_s=\sup_{t>0}t^s\exp(-2t)<\infty$。去掉有限多个圈后使剩余的 $d_C^{-s}$ 之和小于 $\epsilon/M_s$，尾项就至多 $\epsilon p^{-s}$，去掉的每圈付常数 1 即可。连同中带和有限个小 n 的例外选取 C，得到全称界。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → Finset ℕ := fun n => Finset.Icc 3 (6 * n + 2); let E : ℕ → Finset ℕ := fun n => (V n).filter (fun x => T x ≤ 6 * n + 2); let h : ℕ → Finset ℕ → ℕ := fun n s => ((E n).filter (fun x => ¬ (x ∈ s ↔ T x ∈ s))).card; let H : ℕ → ℕ → ℕ := fun n r => ((V n).powerset.filter (fun s => h n s = r)).card; let B : ℕ → ℕ → ℕ := fun n r => 2 ^ n * Nat.choose (5 * n) r; ∀ a v : ℝ, 0 < a → 0 < v →
    (∀ d w : ℕ, 0 < d → 0 < w →
       (w : ℝ) * Real.log 3 < (d : ℝ) * Real.log 2 →
       a * (w : ℝ) ^ (-v) ≤ (d : ℝ) * Real.log 2 - (w : ℝ) * Real.log 3) →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n r : ℕ, 0 < r → r < 5*n →
      let p : ℝ := ((min r (5*n-r) : ℕ) : ℝ) / (5 * (n : ℝ))
      Real.log (1 + (H n r : ℝ) / (B n r : ℝ)) ≤ C + ε * p ^ (-(19*v/20)))
~~~

</details>
