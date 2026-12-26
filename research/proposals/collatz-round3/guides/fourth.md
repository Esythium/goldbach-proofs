# 从首入奇偶字的四角计数到周期点有界

[全辑索引](../README.md) · [真实截断路径与四次矩模型的边界](fourth_plus.md)

本页列出数学题面和研究提示。折叠的 Lean 部分是需要证明的命题类型。条件定理只证明显式前提下的结论。

- [固定末点与切口余数的双重计数上界](#fourth-cut-lift)　数学推导
- [同一真实末点下的标签碰撞双侧界](#fourth-fibre-decay)　数学推导
- [稀疏窗口上的真实拼接检验与正周期点有界等价](#fourth-window-bridge)　等价定理
- [联合窗口在共同概率律限制下的精确对偶检验](#fourth-common-law)　等价定理
- [四路等和下的钟差与严格正谱之间的缺口](#fourth-clock-mixture)　数学推导

给定两条真实快捷路径，交换前半段的奇偶输入串，保留各自的后半段。两份新字在 $I_{2n}$ 中各有唯一的起点。它们在原定时刻各自保住末点的比例，能否在一批增长的测试窗里保持足够大？下文证明这一问题的精确形式与正周期点有界等价。比例下界本身仍然开放。后两题回到独立等待的四路矩模型，检验多个频率能否来自共同概率律。两个问题使用不同的抽样和筛选。

## 记号和阅读顺序

$T(2a)=a,\ T(2a+1)=3a+2$，$U_t=T^t$，第 0 步取起点。$I_t=[2^t,2^{t+1})\cap\mathbb N$。$K_t$ 统计时刻 $0,\ldots,t-1$ 的奇输入，称为奇重。令 $J_n(x)=(K_n(x),U_n(x\bmod 2^n))$。记 $q_0=1,\ q_i=2\cdot3^{i-1}$ 对 $i\ge1$，$\gamma=(2+\sqrt3)/6$。$P_r=\{z>0:\exists a\in[1,r]\cap\mathbb N,\ T^az=z\}$，它向前不变，故第 $2n+2$ 步在集合内且前一步在集合外就是恰好在该步首次进入。对正整数 $m$ 取 $r=3^m,\ n=400r^2$，从 $I_{2n}$ 选这些起点。记总数为 $A_m$，同标签有序对数为 $R_m$，可重复取样。

为什么这个碰撞量是四次矩？用前半奇偶字 $a$ 为行，把后半奇偶字 $b$ 和实际末点 $y$ 合起来作列 $c=(b,y)$。对每个通过筛选的完整字在相应格填 1，余格填 0，得矩阵 $B$。由下面的拼接引理，两行共用任一非零列当且仅当它们在该列能保末点拼接，且同标签行在所有列取值相同。于是
$$
 R_m=\sum_{a,a',c,c'} B_{ac}B_{a'c'}B_{ac'}B_{a'c}
     =\operatorname{tr}((BB^{\mathsf T})^2).
$$
这是奇异值的四次和，等于标签重数的平方和。若删去列中的末点，四角仍在表中已经不足以保证末点没有改变。

下列结果按证明依赖顺序展开，均为普通数学推导。首入路线沿用 [首入表的奇偶字和末点记数](https://github.com/Esythium/goldbach-proofs/blob/7c9445915fd4044de47845618328794ee011cdc7/research/proposals/collatz-recurrence/routes/return.md) 的起点区间和时刻。$F_3$ 表示全体正周期点有界，容许有限多个非平凡圈，也未排除逃逸。末节的联合窗口测试可单独阅读。

### 拼接引理与标签范围（fourth-swap-code）

快捷映射 T 偶数减半，奇数 x 送到 (3x+1)/2。Jₙ(x) 的两项为前 n 个输入中奇数的个数与 Tⁿ(x mod 2ⁿ)，从时刻 0 起，取最小非负余数。记 Iₜ=[2ᵗ,2^(t+1)) 的整数集。对任意非负整数 n,h 和 x,y∈Iₙ₊ₕ，证明恰有一个 z∈Iₙ₊ₕ 使以下条件同时成立。它的前 n 个输入奇偶性逐项同 x，后 h 个逐项同 y，且它与 y 在第 n+h 步同值当且仅当 Jₙ(x)=Jₙ(y)。另证对所有非负整数 n,d 满足 n≥4d 时，Iₙ 上前 n 个输入中至多 d 个为奇数的起点恰取到 3ᵈ 个不同的 Jₙ 值。

设 $K_t$ 数前 $t$ 个输入中的奇数，$U_t=T^t$。先列出三个基本事实，后续各题也会用到。

1. 相同的 $t$ 位奇偶字迫使起点模 $2^t$ 同余。由末态模 1 同余逐步倒推，每一步把同余模数乘 2，遇到奇步再消去可逆的 3。反过来起点差是 $2^t a$ 时前 $t$ 步同字，末态差为 $3^{K_t}a$，逐步代入即得。所以任一段 $2^t$ 个连续非负整数与所有长 $t$ 的奇偶字双射。
2. 若 $b<2^t$，则 $U_tb<3^{K_t(b)}$。对 $t$ 归纳，从 $t$ 到 $t+1$ 时用平移公式先得 $U_t b<2\cdot3^{K_t(b)}$。偶数折半，奇数至多为 $2\cdot3^{K_t(b)}-1$，故下一步满足所求。于是 $x\in I_t$、奇重 $k$ 时 $3^k\le U_tx<2\cdot3^k$。若 $k>0$，最后的奇步给出模 3 的单位，后续折半保持它，左端严格。若 $k=0$ 则为 1。各带不交。
3. 固定 $i\ge1$，单位 $u$ 满足 $0<u<3^i$。从 $3^i+u$ 倒走 $i$ 个奇步骤，每次从 $v$ 选 $b\ge1$，转到 $(2^b v-1)/3$。可令 $2^bv$ 模 9 为 4 或 7，因为对于单位 $v$，最初六个 $b$ 中有两个合格，按奇偶分在 $\{1,3,5\}$ 或 $\{2,4,6\}$ 中，最小者至多 4。所得前驱为正奇单位，正走一次奇步及 $b-1$ 次偶步恰回 $v$。总耗时至多 $4i$。不足 $n$ 步在最早端补偶步，即乘相应的 2 的幂。由平移和余量范围，任意起点 $a$ 都有 $\lfloor U_na/3^{K_n(a)}\rfloor=\lfloor a/2^n\rfloor$，故构造所得在 $I_n$，其标签是 $(i,u)$。

现在唯一拼接字给出 $z$。若末点相同，第二条说明总奇重相同，后段相同推出前段奇重同为 $i$。在后段各同奇偶分支上倒推得 $U_nz=U_ny$。把它们分别模 $3^i$ 取最小非负余数，根据第一、二条所得正是 $J_n(x),J_n(y)$ 的第二项。反过来若标签相同，切口两状态之差是 $3^i$ 的倍数，又因后段同字是 $2^h$ 的倍数。后段奇重若为 $j$，则末态差是 $3^{i+j}$ 的倍数，两末态同处长度 $3^{i+j}$ 的半开区间，故必相等。$n=0$ 或 $h=0$ 仍适用。

最后每个 $i>0$ 的标签第二项只能是上述单位，共 $q_i=2\cdot3^{i-1}$ 个，第三条在 $n\ge4d$ 时对 $i\le d$ 全部实现。加上全偶的 $(0,0)$，一共 $1+\sum_{i=1}^d q_i=3^d$ 个。这个上界对较小的 $n$ 也成立。

## fourth-cut-lift

**固定末点与切口余数的双重计数上界**　数学推导　[L-collatz-fourth-cut-lift](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-fourth-cut-lift)

快捷映射 T 偶数减半，奇数 x 送到 (3x+1)/2。Jₙ(x) 的两项为前 n 个输入中奇数的个数与 Tⁿ(x mod 2ⁿ)，从时刻 0 起，取最小非负余数。取非负整数 n,h,u，正整数 i,j 及整数 3^(i+j)&lt;y&lt;2·3^(i+j)，3 不整除 y。令 N 数 [2^(n+h),2^(n+h+1)) 中满足 T^(n+h)x=y 且 Jₙ(x)=(i,u) 的整数。写 qₐ=2·3^(a−1)，C 表示二项式系数。证明 qᵢ·3^(j−1)·qᵢ₊₁·N≤C(n+3i,i)·[C(h+3j,j)+qᵢ₊₁C(h+3j,j−1)]。

<details><summary>English statement and starting points</summary>

The shortcut map T halves even inputs and sends odd x to (3x+1)/2. Write Jₙ(x) for the pair consisting of the number of odd inputs at times 0 through n−1 and Tⁿ(x mod 2ⁿ), using the least nonnegative remainder. Take nonnegative integers n,h,u, positive integers i,j and an integer y strictly between 3^(i+j) and 2·3^(i+j) with 3 not dividing y. Let N count integer starts in [2^(n+h),2^(n+h+1)) with T^(n+h)x=y and Jₙ(x)=(i,u). Put qₐ=2·3^(a−1) and let C denote a binomial coefficient. Prove qᵢ·3^(j−1)·qᵢ₊₁·N≤C(n+3i,i)·[C(h+3j,j)+qᵢ₊₁C(h+3j,j−1)].

The endpoint bands in return-band force exactly j odd inputs in the last h steps. Read the suffix backwards, stopping before the earliest odd input and keeping the possible extra even steps at the cut. Use the power period of return-units on the last reverse gap and order the preceding choices by admissibility modulo nine. Derive the rounding term and the prefix count. Uniform independent sampling of the halves is unjustified. Dropping the extra even steps changes the condition. Omitting qᵢ₊₁ loses the saving needed in the fibre estimate.

</details>

**如何着手**　由 return-band 可知后 h 个输入恰含 j 个奇数。先从 y 倒推到后段中最早的奇输入之前，保留切口附近可能有的补偶步。用 return-units 的幂周期约束最后一个逆间距，再把已读间距按模 9 的合法位置排序。交付需要精确给出允许位置的误差和前段字数，两段不能分别按均匀余数抽样。少算补偶步会得到另一个条件。缺少 qᵢ₊₁ 的上界不能给出下一题的指数节省。

**纸面推导**

用拼接引理中的带宽和奇偶字双射。无合格起点时显然。否则前、后段奇重分别为 $i,j$，且 $0<u<3^i$ 是单位。

**逆间距计数。** 从单位末点 $v$ 向前追溯一次奇输入，使用 $v\mapsto (2^b v-1)/3$，$b\ge1$。若更早还有奇输入，必须令 $2^b v\bmod9\in\{4,7\}$。每 6 个连续位置中有 2 个可选，按每组六个从 1 开始排序，两个位置分别落在 $[1,4],[3,6]$。把每个可选位置依次对应三个普通正整数 $a$，即第 $s$ 个对应 $3s-2,3s-1,3s$，恒有 $|a-b|\le3$。若是整段最早的奇输入，允许所得数是 3 的倍数，只需 $2^b v\equiv1\bmod3$，此时每个允许位置对应两个普通正整数且 $|a-b|\le1$。每步从当前 $v$ 重算排序，给定普通间距就唯一确定原间距。倒读的总间距不足段长时在最早端补偶步。不同实际奇偶字对应不交的普通间距串。

设一段长 $s$、含 $l\ge1$ 个奇输入，要求末点 $z$ 位于相应开带且为单位。数这样的带内起点为 $N_s(z)$。每份实际历史对应 $q_l$ 份普通串，普通正间距的部分和是递增位置，故
$$
 \binom{\max(0,s-3l)}l\ \le\ q_l N_s(z)\ \le\ \binom{s+3l}l. \tag{1}
$$
左式是从总预算不超过 $s-3l$ 的普通串反向构造，末点所属带保证起点落在所需区间。对前段字单独取 $I_n$ 内代表，要求末点 $3^i+u$。由 (1)，前段字数至多 $\binom{n+3i}i/q_i$。

**后段还要满足切口条件。** 从 $y$ 倒走 $j-1$ 个奇输入，记已耗步数 $S$、当下数 $v$。最后一个间距 $b$ 后有 $h-S-b$ 个补偶步。切口值 $z$ 满足
$$
3z=2^{h-S}v-2^{h-S-b},\qquad z\equiv u\bmod 3^i .
$$
因而 $2^{h-S-b}$ 模 $3^{i+1}$ 被唯一指定。2 的阶恰为 $q_{i+1}$。这可从 $4=1+3$ 起逐次立方，得到 $v_3(4^{3^t}-1)=t+1$，乘以与 3 互素的指数不改变赋值，奇指数先由模 3 排除。于是可选 $b$ 至多 $(h-S)/q_{i+1}+1$ 个，右端的 1 保留取整误差。

上述每组已耗间距都对应 $3^{j-1}$ 份普通串，普通和 $A\le S+3(j-1)$。对每份有 $h-S\le h+3j-A$。将其放宽到全部普通和不超过 $h+3j$ 的 $j-1$ 元串，常数 1 的总和为 $\binom{h+3j}{j-1}$，$h+3j-A$ 的总和为 $\binom{h+3j}j$，后者相当于再加一个正间距。即使 $j=1$，空前缀也满足这两式。因此后段字数至多
$$
 \frac{\binom{h+3j}j+q_{i+1}\binom{h+3j}{j-1}}{3^{j-1}q_{i+1}}.
$$
每个前后段字对至多一份真实起点，乘起两界即可。全过程没有对条件分布作均匀性假设。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let U : ℕ → ℕ → ℕ := fun n x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) n; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let K : ℕ → ℕ → ℕ := fun n x => ((Finset.range n).filter (fun t => U t x % 2 = 1)).card; let J : ℕ → ℕ → ℕ × ℕ := fun n x => (K n x, U n (x % (2 ^ n))); let q : ℕ → ℕ := fun a => 2 * 3 ^ (a - 1); ∀ n h i j y u : ℕ, 0 < i → 0 < j → 3 ^ (i + j) < y → y < 2 * 3 ^ (i + j) → y % 3 ≠ 0 → let N := ((I (n + h)).filter (fun x => U (n + h) x = y ∧ J n x = (i,u))).card; q i * 3 ^ (j - 1) * q (i + 1) * N ≤ Nat.choose (n + 3 * i) i * (Nat.choose (h + 3 * j) j + q (i + 1) * Nat.choose (h + 3 * j) (j - 1)))
~~~

</details>

## fourth-fibre-decay

**同一真实末点下的标签碰撞双侧界**　数学推导　[L-collatz-fourth-fibre-decay](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-fourth-fibre-decay)

快捷映射 T 偶数减半，奇数 x 送到 (3x+1)/2。Jₙ(x) 的两项为前 n 个输入中奇数的个数与 Tⁿ(x mod 2ⁿ)，从时刻 0 起，取最小非负余数。给定正整数 k 和 n≥100k²，取 3ᵏ&lt;y&lt;2·3ᵏ 且不被 3 整除的整数 y。令 A 为 [2^(2n),2^(2n+1)) 中满足 T^(2n)x=y 的整数个数，E 为这些整数中 Jₙ 相同的有序对数，允许两项相同。置 γ=(2+√3)/6。证明 A&gt;0 且 γᵏ/[4(k+1)]≤E/A²≤32(γᵏ+k/n)，同一估计须对每个允许的 y 成立。

<details><summary>English statement and starting points</summary>

The shortcut map T halves even inputs and sends odd x to (3x+1)/2. Write Jₙ(x) for the pair consisting of the number of odd inputs at times 0 through n−1 and Tⁿ(x mod 2ⁿ), using the least nonnegative remainder. For positive integers k and n≥100k² choose any integer y strictly between 3ᵏ and 2·3ᵏ not divisible by 3. Let A count integers in [2^(2n),2^(2n+1)) with T^(2n)x=y. Let E count ordered pairs among them with equal Jₙ, including identical pairs. Put γ=(2+√3)/6. Prove A&gt;0 and γᵏ/[4(k+1)]≤E/A²≤32(γᵏ+k/n) uniformly over those y.

First compare the conditional number of odd inputs in the first half with fair binomial masses using ordered inverse gaps. Sum squares within each layer for the lower bound and impose the cut congruence for the upper bound. Handle both edge layers separately. Absolute errors for one fixed endpoint need not suffice when k grows. Prove both sides with the same γ and the stated constants. An average over endpoints would not control those selected by first entry. At quadratic length k/n may dominate. A pure exponential upper bound is not required for the periodic point test.

</details>

**如何着手**　先用逆间距排序把前半奇步数的分布与公平二项分布逐格比较。按层作平方和给下界，配合切口同余给上界。两端只有一段含奇步，须另算。固定末点的绝对误差估计在 k 增长时未必够用。交付要求两侧共用 γ 和所有给定常数。只证明平均末点估计不能控制首入表选择的末点。二次预算下 k/n 仍可能主导，本题没有要求纯指数上界，结论用于全表相关的周期界判据。

**纸面推导**

沿用 fourth-cut-lift 的普通间距对应。以 $N_{iu}$ 数标签 $(i,u)$ 的起点，$N_i=\sum_u N_{iu}$，$j=k-i$。令 $p_i=2^{-k}\binom ki$。从 (1) 得
$$
 \binom{2n-3k}k\le q_k A\le\binom{2n+3k}k ,
$$
故 $A>0$。从末端倒读的 $k$ 个部分和中恰有 $j$ 个不超过 $n$。普通串的每个部分和偏差至多 $3k$。下侧可把前 $j$ 个普通部分和放在 $[1,n-3k]$，余下的放在 $[n+3k+1,2n-3k]$。上侧前 $j$ 个限于 $[1,n+3k]$，后 $i$ 个限于 $[n-3k+1,2n+3k]$，忽略区间重叠所带来的次序约束。因此
$$
 \binom{n-3k}j\binom{n-6k}i\le q_k N_i
 \le \binom{n+3k}j\binom{n+6k}i.
$$
用 $\binom ab$ 介于 $(a-b+1)^b/b!$ 和 $a^b/b!$ 之间，$N_i/(Ap_i)$ 的上下界可分别取
$$
 \left(\frac{n+6k}{n-2k}\right)^k,\qquad
 \left(\frac{n-7k}{n+2k}\right)^k .
$$
因 $n\ge100k^2$，上界至多 $\exp(8k^2/(n-2k))<2$，下界至少 $1-9k^2/(n+2k)>1/2$。故 $p_i/2\le N_i/A\le2p_i$，包括 $i=0,k$。

同一 $i$ 至多有 $3^i$ 个标签，故 Cauchy 两次给出
$$
 \frac E{A^2}=\sum_{i,u}(N_{iu}/A)^2
 \ge\frac14\sum_i p_i^2 3^{-i}
 \ge\frac{(\sum_i p_i3^{-i/2})^2}{4(k+1)}
 =\frac{\gamma^k}{4(k+1)} .
$$
这里 $\gamma=((1+1/\sqrt3)/2)^2$。

若 $0<i<k$，套用 fourth-cut-lift，注意 $q_k/(q_i3^{j-1})=3$，且 $\binom{n+3j}{j-1}/\binom{n+3j}j=j/(n+2j+1)\le k/n$。上面的二项式上侧比较同样给出
$$
 N_{iu}/A\le6p_i(1/q_{i+1}+k/n)\le6p_i(3^{-i}+k/n).
$$
逐层用最大项乘该层总和，内部贡献至多 $12\sum_i p_i^2(3^{-i}+k/n)\le12(\gamma^k+k/n)$，最后用了非负数的平方和不超过和的平方。两端分别按整层质量的平方计，总共至多 $8\cdot4^{-k}$。因 $1/4<\gamma$，相加满足题界。对 $k=1$ 内层为空，不使用后段含奇步的估计。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let U : ℕ → ℕ → ℕ := fun n x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) n; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let K : ℕ → ℕ → ℕ := fun n x => ((Finset.range n).filter (fun t => U t x % 2 = 1)).card; let J : ℕ → ℕ → ℕ × ℕ := fun n x => (K n x, U n (x % (2 ^ n))); let g : ℝ := (2 + Real.sqrt 3) / 6; ∀ n k y : ℕ, 0 < k → 100 * k ^ 2 ≤ n → 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 → let S := (I (2 * n)).filter (fun x => U (2 * n) x = y); let E := ((S ×ˢ S).filter (fun w => J n w.1 = J n w.2)).card; 0 < S.card ∧ g ^ k / (4 * ((k : ℝ) + 1)) ≤ (E : ℝ) / (S.card : ℝ) ^ 2 ∧ (E : ℝ) / (S.card : ℝ) ^ 2 ≤ 32 * (g ^ k + (k : ℝ) / (n : ℝ)))
~~~

</details>

## fourth-window-bridge

**稀疏窗口上的真实拼接检验与正周期点有界等价**　等价定理　[L-collatz-fourth-window-bridge](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-fourth-window-bridge)

快捷映射 T 偶数减半，奇数 x 送到 (3x+1)/2。Jₙ(x) 的两项为前 n 个输入中奇数的个数与 Tⁿ(x mod 2ⁿ)，从时刻 0 起，取最小非负余数。Pᵣ 含在 1 至 r 步内回返的正整数。令 r=3ᵐ，n=400r²。Aₘ 数 [2^(2n),2^(2n+1)) 内第 2n+2 步在 Pᵣ 而第 2n+1 步不在 Pᵣ 的整数起点。Rₘ 数其中 Jₙ 相同的有序起点对，允许重复。证明全体正周期点有共同上界，当且仅当存在正整数 C，使每个整数 L≥1 都有一个整数 L≤m≤2L 满足 4ᵐAₘ²≤C·5ᵐRₘ。Aₘ=0 时该次检验通过。只要求证明等价式。

<details><summary>English statement and starting points</summary>

The shortcut map T halves even inputs and sends odd x to (3x+1)/2. Write Jₙ(x) for the pair consisting of the number of odd inputs at times 0 through n−1 and Tⁿ(x mod 2ⁿ), using the least nonnegative remainder. Let Pᵣ consist of positive integers returning to themselves in 1 to r steps. Set r=3ᵐ and n=400r². Let Aₘ count integer starts in [2^(2n),2^(2n+1)) that are in Pᵣ at time 2n+2 but outside it at time 2n+1. Let Rₘ count ordered pairs of these starts with equal Jₙ, allowing repetition. Prove that the set of all positive periodic points is bounded if and only if there is a positive integer C such that every integer L≥1 admits an integer m between L and 2L inclusive with 4ᵐAₘ²≤C·5ᵐRₘ. An empty table passes its test. Only the equivalence is requested.

The peak witness supplies one endpoint of high odd count without prescribing its share of the whole table. Split by actual endpoints and combine the collision upper bounds by convexity. Use the powers of three bracketing a minimal period p to locate an entire window of indices m to exclude. Prove both directions and control higher cycles and the total mass of low layers. A separate constant for each fixed return cap is insufficient. The equivalence hands boundedness to a uniform splicing test. It supplies no independent lower bound and permits a finite number of nontrivial cycles.

</details>

**如何着手**　已有的峰值见证给出一个高奇重末点，未说明该层占整张首入表多少。先按真实末点拆分，把同一末点下的标签碰撞上界用凸性合并。再选由相邻的 3 的幂划出的区间 3^(L−1)&lt;p≤3^L，令 p 为最小周期，确定需要整个排除的 m 窗口。必须交付两个方向，尤其要控制更高圈和低奇重来源的总贡献。只证明对每个固定回返上限有正常数不能完成归约。等价式将周期有界交给统一的拼接检验，未给独立下界，也不排除有限多个非平凡圈。

**纸面推导**

**有界推出检验。** 若正周期点均不超过 $M$，令 $D$ 足够大使 $3^D>4M$。首入表每个起点在 $2n$ 步后的值 $y$ 满足 $y\le4T^2y\le4M$。末点分层给总奇重小于 $D$。由导读的拼接引理，前段标签至多有 $3^D$ 种，故 Cauchy 给 $A_m^2\le3^D R_m$。取 $C=3^D$ 即可，包括空表。

**无界时取整段反证。** 若有正周期点无界，则最小周期也无界。事实上固定回返长 $p$ 和奇偶字后，展开为 $2^p x=3^K x+B$，其中 $B$ 只由该字决定，两系数不同，至多一解。任意大最小周期 $p$ 的圈有 $p$ 个不同正整数，最高值至少 $p$。取整数 $L\ge2$ 使 $3^{L-1}<p\le3^L$。以下对每个 $L\le m\le2L$，令 $r=3^m,\ n=400r^2$。

设 $M$ 是能在 $r$ 步内回返的正整数中最高者，存在性由上述固定长度有限性得出。写 $d=\lfloor\log_3(4M)\rfloor$。因 $M\ge p$，有 $d\ge L$。对回返长 $a\le r$，仿射余量满足 $0\le B\le3^a-2^a$，这是由每个奇步把旧余量改为 3 倍加 $2^t$，偶步不改而得。正回返有奇步，故 $B>0$，$2^a-3^K\ge1$，从而 $M<3^r$，$d\le r+1\le2r$。

**最高层一定出现。** 圈上全是模 3 的单位。$M$ 的圈内前驱只能是 $w=(2M-1)/3$。若 $4M<2\cdot3^d$ 取 $z=M$，否则取 $z=w$。前者 $4M>3^d$，后者由 $M>2$ 和 $4M<3^{d+1}$ 有 $4w>2M\ge3^d$ 且 $4w<8M/3<2\cdot3^d$。两种情形都使 $y=4z$ 为第 $d$ 层单位，$T^2y=z\in P_r$，$Ty=2z>M$。由 fourth-cut-lift 的 (1) 式和 $n\ge100d^2$，
$$
 A_m\ge \binom{2n-3d}d/q_d\ge\binom{2n}d/(2\cdot3^d)>0.
$$
第二步可用乘积比下界 $(1-4d/(2n))^d\ge1-2d^2/n$。

**全表低层。** 每个入选末点 $y$ 都有 $y\le4M$，故总奇重 $k\le d$。不筛选的第 $k$ 层也只含 $\binom{2n}k$ 个起点。对 $1\le k\le d$ 相邻的组合数比为 $k/(2n-k+1)\le1/(200r)$。因此奇重至多 $L-2$ 的比例至多
$$
 4\cdot 3^d(200r)^{-(d-L+2)}
 =4\cdot3^{L-2}\left(\frac3{200r}\right)^{d-L+2}\le1/r .
$$
此式允许 $M$ 来自其他更高的圈，并未假设某一最高层占正比例。

**全表合并。** 在入选起点中均匀抽样，按 $2n$ 步后的末点 $y$ 分解。条件在 $y$ 后，整批带内原像都在表中，因为后两步的检验只依赖 $y$。记各条件标签律为 $p_y$、相对质量为 $w_y$。全表碰撞率为
$$
 R_m/A_m^2=\left\|\sum_y w_y p_y\right\|_2^2
 \le\sum_y w_y\|p_y\|_2^2
 \le 1/r+32(\gamma^{L-1}+2r/n).
$$
前一不等式是凸性，后一式用低层占比及第四矩的单末点双侧界，$k\ge L-1$ 时总有 $n\ge100k^2$。而 $(4/5)^m\ge(16/25)^L$。因 $\gamma=(2+\sqrt3)/6<16/25$ 且 $1/r\le3^{-L}$，对任一固定正整数 $C$，上述碰撞率在所有充分大的这类 $L$ 上严格小于 $(4/5)^m/C$，整个窗口未通过。故检验蕴含正周期点有界。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let U : ℕ → ℕ → ℕ := fun n x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) n; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let K : ℕ → ℕ → ℕ := fun n x => ((Finset.range n).filter (fun t => U t x % 2 = 1)).card; let J : ℕ → ℕ → ℕ × ℕ := fun n x => (K n x, U n (x % (2 ^ n))); let P : ℕ → ℕ → Prop := fun r x => 0 < x ∧ ∃ p : ℕ, 1 ≤ p ∧ p ≤ r ∧ U p x = x; let S : ℕ → Finset ℕ := fun m => let r : ℕ := 3 ^ m; let n : ℕ := 400 * r ^ 2; (I (2 * n)).filter (fun x => P r (U (2 * n + 2) x) ∧ ¬ P r (U (2 * n + 1) x)); let R : ℕ → ℕ := fun m => let n : ℕ := 400 * (3 ^ m) ^ 2; (((S m) ×ˢ (S m)).filter (fun w => J n w.1 = J n w.2)).card; ((∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → U p x = x → x ≤ M) ↔ (∃ C : ℕ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∃ m : ℕ, L ≤ m ∧ m ≤ 2 * L ∧ 4 ^ m * (S m).card ^ 2 ≤ C * 5 ^ m * R m)))
~~~

</details>

## fourth-common-law

**联合窗口在共同概率律限制下的精确对偶检验**　等价定理　[L-collatz-fourth-common-law](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-fourth-common-law)

取 m≥1 个频率、b≥0 个窗口，L&gt;1，非负矩阵 Q 和 W 分别为 m×m 和 b×m，正整数延迟 lᵢ,hᵤ 及 Aᵢ≥0。写 r=1/L，D=1−r，Xᵢ(x)=cos(2πix/m)，i,x 取 0 至 m−1 的整数。证明以下等价。存在非负序列 C,Hᵢ,Tᵢ 且 C₀=Hᵢ(0)=Tᵢ(0)=1，C 非降且 Cₛ≥Lˢ，沿严格递增子列 ln Cₛ/s→ln L。每个 s 有共同概率表使 Hₛ=CₛEX。Tᵢ(lᵢ)=Aᵢ，Tᵢ(s+lᵢ)≤CₛAᵢ。置 ΔCₜ=Cₜ−Cₜ₋₁。对所有 s≥0 有 Hᵢ(s+1)≤(QHₛ)ᵢ+√(ΔCₛ₊₁Tᵢ(s+1)) 且 ΔCₛ₊ₕᵤ≤(WHₛ)ᵤ。另一条件是对 X、rQX+√(DrˡA)−X、rʰWX−D 的全部坐标任取非负线性组合，总有某个 0≤x&lt;m 使结果非负。幂与根逐项取。

<details><summary>English statement and starting points</summary>

Take m≥1 frequencies, b≥0 windows, L&gt;1, nonnegative matrices Q of size m by m and W of size b by m, positive integer lᵢ,hᵤ and Aᵢ≥0. Write r=1/L, D=1−r and Xᵢ(x)=cos(2πix/m) with i,x from 0 to m−1. Prove equivalence of the following conditions. There are nonnegative sequences C,Hᵢ,Tᵢ all starting at 1, with C nondecreasing, Cₛ≥Lˢ and ln Cₛ/s tending to ln L along a strictly increasing subsequence. Each s has a common probability law on x with Hₛ=CₛEX. Require Tᵢ(lᵢ)=Aᵢ and Tᵢ(s+lᵢ)≤CₛAᵢ. With ΔCₜ=Cₜ−Cₜ₋₁ require Hᵢ(s+1)≤(QHₛ)ᵢ+√(ΔCₛ₊₁Tᵢ(s+1)) and ΔCₛ₊ₕᵤ≤(WHₛ)ᵤ for every s≥0. The second condition is that every nonnegative linear combination of all coordinates of X, rQX+√(DrˡA)−X and rʰWX−D is nonnegative at some integer 0≤x&lt;m. Powers and roots act by coordinate.

Carl established feasibility without a shared law in moment-joint-windows. Adapt the finite sums to average the entire probability table at each time with common weights. Separate the convex hull of the resulting slack vectors from the orthant. The reverse direction must realize every initial value and delay. Coordinate intervals alone miss an obstruction already at modulus nine. The equivalence gives a test that can exclude abstract growth data. Feasible probability vectors do not produce independent waiting histories or decide periodicity for the integer map.

</details>

**如何着手**　Carl 的 moment-joint-windows 给出不带共同概率表的可行性等价式。先沿其有限和证明对各日的整张表取同一加权平均，再在极限里分离余弦向量的凸包和坐标约束。逆向须还原所有初值和延迟，不能只证必要性。只保留分量区间会漏掉模 9 的分离例。交付该等价式可用于排除某些抽象增长数据。获得可行概率表并不生成独立等待的历史，原映射的周期也不能据此判定。

**纸面推导**

这是对 Carl 的 [联合窗口判据](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ffbf2d8f6597bc20a79ac242ff66f5139e25d4f9/lean/Conjectures/Collatz/MomentJointWindows.lean#L178) 增加一个共同概率律后的结果。记 $B_i=\sqrt{D r^{l_i} A_i}$，定义向量
$$
 F(x)=(X(x),\ rQX(x)+B-X(x),\ (r^{h_u}(WX(x))_u-D)_u).
$$
证明中间条件为存在一个概率表 $p$ 使 $v=\sum_x p(x)X(x)$ 满足 $v\ge0$、$v\le rQv+B$ 和 $D\le r^{h_u}(Wv)_u$，即 $\sum p(x)F(x)$ 各坐标非负。

**序列给出概率表。** 令 $Z_N=\sum_{s=0}^N r^s C_s$，$M_N(f)=\sum_{s=0}^N r^s f_s$。有 $Z_N\ge N+1$，可取一列 $N\to\infty$ 使 $r^NC_N/Z_N\to0$。否则存在 $0<\epsilon<1$ 使最终 $r^NC_N\ge\epsilon Z_N$，故 $Z_N\ge Z_{N-1}/(1-\epsilon)$，$r^NC_N$ 也至少按一个严格大于 1 的底数增长，违反给定的子列极限。

按权 $r^s C_s/Z_N$ 在 $0\le s\le N$ 平均整张 $p_s$，由概率单纯形紧性再取共同子列得 $p$，于是 $M_N(H_i)/Z_N\to v_i$，$0\le v_i\le1$。令 $G_0=1$，$G_s=C_s-C_{s-1}$ 对 $s>0$。则
$$
 M_N(G)=D Z_N+r^{N+1} C_N,\qquad
 M_N(T_i)\le\sum_{s<l_i}r^sT_i(s)+r^{l_i}A_i Z_N.
$$
首项 $H_i(0)=\sqrt{G_0T_i(0)}$。对递推式作有限加权和，转移项非负，去掉截尾限制只会增大右端，根号项用 Cauchy，
$$
 M_N(H_i)\le r\sum_k Q_{ik} M_N(H_k)+\sqrt{M_N(G)M_N(T_i)}.
$$
同理 $M_N(G)\le\sum_{s<h_u}r^sG_s+r^{h_u}\sum_k W_{uk}M_N(H_k)$。同时除以 $Z_N$ 取极限，即得中间条件。

**反向实现。** 置 $C_s=L^s$，$p_0$ 集中于零，$H_i(0)=T_i(0)=1$。正日期统一取 $p_s=p$，$H_i(s)=C_sv_i$，$T_i(s)=r^{l_i}A_i C_s$。则 $T_i(l_i)=A_i$ 且延迟界取等。正时刻的增量恰为 $DC_s$。代回两个递推不等式，正起始日由中间条件保证，零起始日用 $\mathbf1\ge v$ 及 $Q,W$ 非负。对数增长沿全部正整数日期成立。

**消去概率表。** 若中间条件成立，任一非负系数组合线上取期望均非负，故至少一处非负。反之设 $F(x)$ 的有限凸包不遇非负正交象限。取凸包上使 $\sum_i\min(z_i,0)^2$ 最小的 $z$，置 $\lambda_i=-\min(z_i,0)$。最小值严格为正。沿从 $z$ 到 $F(x)$ 的线段取右导数，得 $\lambda\cdot F(x)\le\lambda\cdot z=-\|\lambda\|_2^2<0$ 对所有 $x$ 成立，违反题设。三个分组恰对应三组非负系数。

**严格性例。** 令 $m=9$，一个窗口，$Q=0,L=2,l_i=h_0=1$，只给 $W_{0,1}=1$，其余为零。取 $A_i=4$ 在 $0,1,8$，其他位置为 0。单独的分量约束允许 $v$ 在 $0,1,8$ 为 1，其余为 0。共同概率律必须由窗口给出 $v_1=1$，只能集中在 0，和 $v_2\le0$ 矛盾。还可给明确对偶系数。取递推第 2 行系数 1、窗口系数 8，其余为零，得到 $-\cos(2t)+4(\cos t-1)=-1-2(\cos t-1)^2<0$。这只是规定的抽象参数分离，不能据此推断某个几何等待律的真实增长率。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact ∀ (m b : ℕ) (L : ℝ) (Q : Fin m → Fin m → ℝ) (l : Fin m → ℕ)
      (A : Fin m → ℝ) (h : Fin b → ℕ) (W : Fin b → Fin m → ℝ),
    0 < m → 1 < L → (∀ i k, 0 ≤ Q i k) → (∀ i, 0 < l i ∧ 0 ≤ A i) →
    (∀ u, 0 < h u) → (∀ u k, 0 ≤ W u k) →
    let r : ℝ := 1 / L
    let D := 1 - r
    let X : Fin m → Fin m → ℝ := fun i x =>
      Real.cos (2 * Real.pi * (i.val : ℝ) * (x.val : ℝ) / (m : ℝ))
    ((∃ (C : ℕ → ℝ) (H T : Fin m → ℕ → ℝ) (p : ℕ → Fin m → ℝ),
      C 0 = 1 ∧ Monotone C ∧ (∀ n, L^n ≤ C n) ∧
      (∃ f : ℕ → ℕ, StrictMono f ∧ Filter.Tendsto
        (fun n => Real.log (C (f n)) / (f n : ℝ)) Filter.atTop (nhds (Real.log L))) ∧
      (∀ s x, 0 ≤ p s x) ∧ (∀ s, ∑ x, p s x = 1) ∧
      (∀ i s, H i s = C s * ∑ x, p s x * X i x) ∧
      (∀ i, H i 0 = 1 ∧ T i 0 = 1 ∧ T i (l i) = A i) ∧
      (∀ i s, 0 ≤ H i s ∧ 0 ≤ T i s) ∧
      (∀ i s, H i (s+1) ≤ (∑ k, Q i k * H k s) +
        Real.sqrt ((C (s+1) - C s) * T i (s+1))) ∧
      (∀ i s, T i (s + l i) ≤ C s * A i) ∧
      (∀ u s, C (s + h u) - C (s + h u - 1) ≤ ∑ k, W u k * H k s)) ↔
    (∀ (a c : Fin m → ℝ) (d : Fin b → ℝ), (∀ i, 0 ≤ a i) →
      (∀ i, 0 ≤ c i) → (∀ u, 0 ≤ d u) → ∃ x : Fin m,
       0 ≤ (∑ i, a i * X i x) +
         (∑ i, c i * (r * (∑ k, Q i k * X k x) + Real.sqrt (D * r ^ (l i) * A i) - X i x)) +
         (∑ u, d u * (r ^ (h u) * (∑ k, W u k * X k x) - D))))
~~~

</details>

## fourth-clock-mixture

**四路等和下的钟差与严格正谱之间的缺口**　数学推导　[L-collatz-fourth-clock-mixture](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-fourth-clock-mixture)

取正整数 n,m。从模 n 标签和模 m 钟值组成的任意联合概率表独立抽四份。证明前两标签之和等于后两标签之和的事件概率严格正。在此事件下，第一与第三钟值之差的条件律是至多 n 个自相关律的凸组合。概率 f 的自相关律在 t 处取 ∑ₓ f(x+t)f(x)。另证模 9 上 p(0)=99/200，p(1)=p(−1)=101/400，余处为零，是一张概率表，每个 k=0,…,8 的 Fourier 系数 99/200+(101/200)cos(2πk/9) 都严格正，却无法写成任何有限个自相关律的凸组合。

<details><summary>English statement and starting points</summary>

For positive integers n and m take four independent draws from any joint probability table of a label modulo n and a clock modulo m. Prove that the first two labels sum to the same value as the last two with positive probability. Given this event, the first clock minus the third has a law that is a convex combination of at most n autocorrelation laws. For a probability f its autocorrelation at t is the sum of f(x+t)f(x) over x. Also prove that the table on residues modulo 9 with p(0)=99/200, p(1)=p(−1)=101/400 and zero elsewhere is a probability law, has strictly positive Fourier coefficients 99/200+(101/200)cos(2πk/9) for k=0 through 8, yet is no finite convex combination of autocorrelation laws.

The mixed character identity in moment-mixed-character gives nonnegative Fourier coefficients under equal label sums. Fix their common sum and compare the conditional clock laws on the two sides. Supply a probability table even for a sum of zero weight. At modulus nine check which differences are allowed within any component of positive weight, then compare the mass at zero. Prove the general decomposition, strict positivity and exclusion of every finite mixture. The example rules out using positive spectrum as a substitute for the four histories. It does not refute a growth claim for a particular waiting law.

</details>

**如何着手**　由 moment-mixed-character 可知四路等和下的钟差有非负 Fourier 系数。先固定两边共同的标签和，比较两份钟值的条件分布。共同和不可能取到的格需另补概率。对于模 9 的表，先检查任一正权成分的支集允许哪些差，再比较零点质量。交付须包含任意表的分解、谱的严格正性和任意有限混合的排除。反测表只能否定以正谱代替四路来源，不能反驳具体等待律的增长结论。

**纸面推导**

记两次抽样为 $a,b$，令 $B_z(x)=\Pr(a_1+b_1=z,\ a_2=x)$，$s_z=\sum_x B_z(x)$。独立两对的标签和相等的概率为 $Z=\sum_z s_z^2>0$，因为 $\sum_z s_z=1$。若 $s_z>0$，令 $f_z(x)=B_z(x)/s_z$，否则令 $f_z$ 集中于 0。两边共同和为 $z$ 且钟差为 $t$ 的未归一质量为 $\sum_x B_z(x+t)B_z(x)$。除以 $Z$ 再对 $z$ 求和得到所求，取权 $w_z=s_z^2/Z$。直接展开先分组再归一，因而没有在仅知道两和相等时假定两份钟独立。

模 9 例各项非负且总和为 1。变换时两项相反频率相加即题示余弦式。网格角与 $\pi$ 的最小距离为 $\pi/9$，故余弦至少 $-\cos(\pi/9)$。在 $[0,\pi/2]$ 用 $\sin u\ge2u/\pi$，得到 $\cos(\pi/9)=1-2\sin^2(\pi/18)\le79/81$，所以系数至少 $(99-101\cdot79/81)/200>0$。

若能分解，每个正权成分 $f$ 的支集内任意两点之差均在 $\{0,1,-1\}$，否则非负求和会在零质量处给出正值。平移一支集点到 0 后另外两种候选不能同时出现，因其差为 2。故支集至多两点，零差概率 $\sum f(x)^2\ge1/2$。凸组合也至少为 $1/2$，与 $99/200$ 矛盾。这个限制在四路等和来源层面成立，前节允许的任意概率律没有自动满足它。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact ((∀ (n m : ℕ) [NeZero n] [NeZero m] (p : ZMod n × ZMod m → ℝ),
    (∀ x, 0 ≤ p x) → (∑ x, p x) = 1 →
    let F : ZMod m → ℝ := fun t =>
      ∑ a : ZMod n × ZMod m, ∑ b : ZMod n × ZMod m, ∑ c : ZMod n × ZMod m, ∑ d : ZMod n × ZMod m,
        if a.1 + b.1 = c.1 + d.1 ∧ a.2 - c.2 = t then p a * p b * p c * p d else 0
    let Z := ∑ t, F t
    0 < Z ∧ ∃ (w : ZMod n → ℝ) (f : ZMod n → ZMod m → ℝ),
      (∀ z, 0 ≤ w z) ∧ (∑ z, w z) = 1 ∧ (∀ z x, 0 ≤ f z x) ∧
      (∀ z, ∑ x, f z x = 1) ∧
      (∀ t, F t / Z = ∑ z, w z * ∑ x, f z (x + t) * f z x)) ∧
    (let p : ZMod 9 → ℝ := fun t => if t = 0 then 99 / 200 else
       if t = 1 ∨ t = -1 then 101 / 400 else 0
     (∀ t, 0 ≤ p t) ∧ (∑ t, p t) = 1 ∧
     (∀ k : Fin 9, 0 < (99 : ℝ) / 200 + (101 : ℝ) / 200 *
       Real.cos (2 * Real.pi * (k.val : ℝ) / 9)) ∧
     ¬ (∃ (d : ℕ) (w : Fin d → ℝ) (f : Fin d → ZMod 9 → ℝ),
       (∀ z, 0 ≤ w z) ∧ (∑ z, w z) = 1 ∧ (∀ z x, 0 ≤ f z x) ∧
       (∀ z, ∑ x, f z x = 1) ∧
       (∀ t, p t = ∑ z, w z * ∑ x, f z (x + t) * f z x))))
~~~

</details>
