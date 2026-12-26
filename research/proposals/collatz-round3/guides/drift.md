# 正整数周期的乘性漂移与近共振频率

[全辑索引](../README.md) · [正周期点的对数相位、整圈检测与误差传播](drift_plus.md)

本页列出数学题面和研究提示。折叠的 Lean 部分是需要证明的命题类型。条件定理只证明显式前提下的结论。

- [相邻真数的对数相位差估计](#drift-pairs)　数学推导
- [有限盒奇末点的稀疏频率判据](#drift-cutoff)　等价定理
- [近共振的奇整数表与加权平方和的局限](#drift-grid)　数学推导
- [既约方向按含谷值与重数的权排列](#drift-ranked)　数学推导

若把整圈的奇数点投到对数圆周上，几乎每一步都像旋转 $\log_2 3$，但每一步都有一个正的校正。这个校正可以控制大部分频率上的总能量。假如正周期点无界，少数接近共振的频率就必须合计保留很大的振幅。本文证明这一归约，并给出仅靠平均界无法继续的一类具体整数表。

这里的 $F_3$ 表示所有正周期点统一有界。即使证得这一点，仍须分开讨论有限多个周期的识别及是否存在逃逸的轨道。下文的归约并未证明 $F_3$。

## 统一约定

$T(x)$ 在正偶数上等于 $x/2$，在正奇数上等于 $(3x+1)/2$。$T^0$ 为恒等。每个正整数本原圈 $C$ 按最小点 $m$ 与最短正周期 $A$ 只计一次。$K$ 计时刻 $0,\ldots,A-1$ 中的奇输入。记
$$\lg x=\log_2 x,\quad \alpha=\lg3,\quad \Delta=A-K\alpha,\quad g=\gcd(A,K),\quad (a,k)=(A/g,K/g),\quad d=\Delta/g.$$
由全圈倍率乘积为 1 可知 $\Delta=\sum_{x\in C,\ x\ {\rm 奇}}\lg(1+1/(3x))>0$。写
$$U(x)=\exp(2\pi i\lg x),\qquad D(h)=|1-U(3)^h|,\qquad R_H=\{1\le h\le2H:\ H D(h)^{100}\le1\}.$$
频率 $h$ 和尺度 $H$ 取正整数。对整圈并 $S$，$P(h)$ 表示其奇点的 $U(x)^h$ 之和。对直接给定的奇数表则取整张表的和。$B$ 是非负整数，$A_B$ 是下面有限盒试验的去重奇末点集，$P_B$ 为该集合的相位和。$O$ 与 $\ll$ 中未特别指明的常数都取绝对常数。

## 起点 · 正周期点计数

正周期点的计数界沿用 L-collatz-peak-points。为使后面的常数与严格指数可以核查，写出论证。

以下写 $\alpha=\log_2 3$，$s=19/20$。先证明一个会反复用到的已知估计。正周期点中不超过 $2^t$ 的个数 $p_t$ 满足 $p_t\le c r^t$，其中 $1<r<2^s$。

设 $w_t(x)$ 计前 $t$ 步的奇输入，$\lambda=12/7$。对 $1\le x\le2^t$，从 $x$ 与 $x+2^t$ 出发，在第 $i\le t$ 步的差为 $2^{t-i}3^{w_i(x)}$。在 $i<t$ 时差为偶数，两者走同一分支，从而归纳成立。第 $t$ 步差为奇数，接下来的输入奇偶相反，故
$$\sum_{x=1}^{2^t}\lambda^{w_t(x)}=(1+\lambda)^t.$$
由 $3^{147}<2^{233}$，若 $2^t<4\cdot3^{w_t(x)}$，则 $w_t(x)+2>147t/233$。这种输入至多 $\lambda^2 r^t\le4r^t$ 个，其中 $r=(1+\lambda)\lambda^{-147/233}$，显然 $r>1$，而 $r^{20}<2^{19}$ 等价于可直接乘方核实的整数不等式 $19^{4660}<2^{4427}7^{1720}12^{2940}$。

对其余输入，逐步展开 $2^tT^t x$，每个奇步的加一项至多贡献 $2^i3^{w_t(x)}$，故
$$2^tT^t x\le3^{w_t(x)}(x+2^t-1)\le 2^t\cdot 2^{t-1}\quad(t\ge1).$$
$T^t$ 在正周期点上单射，因为碰撞后可再迭代至两个周期的公倍数。于是 $p_t\le p_{t-1}+4r^t$，从 $p_0\le1$ 得所称估计。特别地，每个 $Y=2^j$ 上，$[Y,2Y)$ 内正周期点至多 $c'Y^s$ 个。由于 $r<2^s$ 严格，按这些区间求和还得 $\sum_{x\ {\rm 正周期点}} x^{-s}<\infty$。

### 整圈上的无权位移估计（drift-displacement）

在正整数上，T 将偶数减半，将奇数 x 变为 (3x+1)/2。令 U(x)=exp(2πi log₂x)，D(h)=|1−U(3)^h|，P(h) 为有限集 S 内各奇数 x 的 U(x)^h 之和。证明存在绝对常数 C>0，使任意满足 T(S)=S 的正整数有限集 S，对每个整数 H≥1 都有 ∑_{h=1}^{2H}D(h)²|P(h)|²≤C H^(39/20)。允许 S 为空或含多个圈。

令 $S_o$ 为 $S$ 中的奇数。有限集上 $T(S)=S$ 使 $T$ 为置换。利用 $U(2y)=U(y)$，总和在 $T$ 下不变，所有偶步项逐项抵消，遂有
$$(1-U(3)^h)\sum_{x\in S_o}U(x)^h
=\sum_{x\in S_o}\left(U(3x+1)^h-U(3x)^h\right).$$
右边按 $Y=2^j$，$Y\le x<2Y$ 分组。每组至多 $O(Y^{19/20})$ 项，依据是正周期点的计数估计，见上面的周期点计数。对组内的差取系数全为 1 的分离相位估计，见下文 drift-pairs。将每组视为频率 $1,\ldots,2H$ 上的向量，其欧氏范数满足
$$\ll\begin{cases}
 H^{1/2}Y^{19/40}&Y\le H,\\
 H Y^{-1/40}&Y>H.
\end{cases}$$
三角不等式与两段等比求和给出总范数 $O(H^{39/40})$，平方即得。所有常数均与 $S$ 无关。

此式也可从 [drift-weighted-boundary](drift_plus.md#drift-weighted-boundary) 取全体点权为 1 得到。有限不变集内每个点恰有一个前驱，正亏损为零。

## drift-pairs

**相邻真数的对数相位差估计**　数学推导　[L-collatz-drift-pairs](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-drift-pairs)

令 U(x)=exp(2πi log₂x)。证明存在绝对常数 C&gt;0，使任意正整数 H,Y，任意由 Y≤x&lt;2Y 内的整数组成的集合 S 和任意复数权 a\_x 都满足 ∑\_{h=1}^{2H}|∑\_{x∈S} a\_x(U(3x+1)^h−U(3x)^h)|²≤C(H+Y)min(1,H/Y)²∑\_{x∈S}|a\_x|²。对 S 无奇偶或迭代条件。

<details><summary>English statement and starting points</summary>

Put U(x)=exp(2πi log₂x). Prove that an absolute C&gt;0 exists such that for all positive integers H,Y, every set S of integers in Y≤x&lt;2Y and all complex weights a\_x one has ∑\_{h=1}^{2H}|∑\_{x∈S} a\_x(U(3x+1)^h−U(3x)^h)|²≤C(H+Y)min(1,H/Y)²∑\_{x∈S}|a\_x|². There is no parity or iteration condition on S.

Each column of logarithmic phases stays separated by a constant times 1/Y around the circle. First prove a single column estimate using a triangular weight, then expand the difference of powers to track the factors when H&lt;Y. The bound must hold uniformly in complex weights. A disproof needs nonzero data with unbounded ratio. Estimating the columns separately loses the saving at low frequencies that permits summation over intervals of large cycle values.

</details>

**如何着手**　同一列对数相位绕圆一周后仍有常数倍 1/Y 的间距。可先用三角权平方和证明单列估计，再展开幂差，追踪 H&lt;Y 时每个因子。完整结果须对复权一致，推翻则要给出比值无界的非零权数据。仅把两列分别估计会丢掉小频率的节省，难以把整圈中所有大整数区间的贡献相加。

**纸面推导**

记 $e(t)=\exp(2\pi i t)$，$\|t\|_{\mathbb T}$ 表示到最近整数的距离。先证一个有限求和估计。若相位 $t_j$ 两两圆距至少 $\delta>0$ 且 $\delta\le1/2$，则对任意复系数 $c_j$，
$$\sum_{h=1}^{2H}\left|\sum_j c_j e(ht_j)\right|^2\ll(H+\delta^{-1})\sum_j|c_j|^2.$$
取 $L=4H+1$。在 $|h|<L$ 上加权 $1-|h|/L$，正频段 $1\le h\le2H$ 上权至少 $1/2$。展开包括负频率的带权平方和得到核
$$F_L(t)=L^{-1}\left|\sum_{j=0}^{L-1}e(jt)\right|^2
=\sum_{|h|<L}(1-|h|/L)e(ht)\le \min\{L,1/(4L\|t\|_{\mathbb T}^2)\}.$$
在整数处只用第一界，第二界来自等比求和与 $|\sin \pi t|\ge2\|t\|_{\mathbb T}$。核非负，每行对角元为 $L$，两侧半圆上第 $j$ 个邻点的距离至少为 $j\delta$。将 $\sum_{j\ge1}\min\{L,(4Lj^2\delta^2)^{-1}\}$ 在 $1/(L\delta)$ 处分开，以积分估计平方倒数尾和，得 $O(\delta^{-1})$。若分点小于 1，直接用第二界即可。以 $2|c_i c_j|\le |c_i|^2+|c_j|^2$ 收尾，得到估计。

对 $b=0,1$ 分别考察 $\log_2(3x+b)$。在 $Y\le x<2Y$ 内，相邻真数至少差 3，跨圆周接缝时 $2(3Y+b)-(3(2Y-1)+b)\ge3$。所有比较中的真数至多 $8Y$，故圆距至少 $1/(8Y)$。记 $u_x=U(3x+1)$，$v_x=U(3x)$。对两组相位分别应用上式及平方三角不等式，得到没有最小值因子的界，已处理 $H\ge Y$。

当 $H<Y$ 时，
$$u_x^h-v_x^h=\sum_{k=0}^{h-1} (u_x-v_x)v_x^k u_x^{-1-k}u_x^h.$$
先对 $k$ 用柯西不等式，损失至多 $2H$。固定 $k<2H$，对 $h>k$ 的平方和可扩至 $1\le h\le2H$，以 $a_x(u_x-v_x)v_x^k u_x^{-1-k}$ 为系数应用刚证的估计。由 $|u_x-v_x|\le 2\pi/(3Y\ln2)$，再对 $k$ 求和给出 $O(H^2Y^{-2}(H+Y)\sum_x |a_x|^2)$。这就覆盖了两个范围。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let U : ℕ → ℂ := fun x => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((Real.log (x : ℝ) / Real.log 2 : ℝ) : ℂ)); ∃ C : ℝ, 0 < C ∧ ∀ H Y : ℕ, 1 ≤ H → 1 ≤ Y → ∀ S : Finset ℕ, (∀ y ∈ S, Y ≤ y ∧ y < 2 * Y) → ∀ a : ℕ → ℂ, (∑ h ∈ Finset.Icc 1 (2 * H), ‖∑ y ∈ S, a y * ((U (3 * y + 1)) ^ h - (U (3 * y)) ^ h)‖ ^ 2) ≤ C * ((H : ℝ) + (Y : ℝ)) * (min 1 ((H : ℝ) / (Y : ℝ))) ^ 2 * (∑ y ∈ S, ‖a y‖ ^ 2))
~~~

</details>

## drift-cutoff

**有限盒奇末点的稀疏频率判据**　等价定理　[L-collatz-drift-cutoff](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-drift-cutoff)

正整数上 T 把偶数减半，奇数 x 变为 (3x+1)/2。取整数 B≥0，从 1 到 B 各走 B 步，仅保留从第 0 步至第 B 步始终不超过 B 的路径。记 A\_B 为这些路径的奇数末点集合，重复值只计一次。令 U(x)=exp(2πi log₂x)，P\_B(h)=∑\_{x∈A\_B}U(x)^h。对正整数 H，记 R\_H 为 1 至 2H 中满足 H|1−U(3)^h|¹⁰⁰≤1 的整数 h。证明下述两条等价。其一，存在自然数 M，任意正整数 y 只要经正步数迭代返回 y 就满足 y≤M。其二，对每个实数 ε&gt;0 都存在自然数 N，使所有 H≥max(1,N) 和所有 B≥0 同时满足 ∑\_{h∈R\_H}|P\_B(h)|≤εH。

<details><summary>English statement and starting points</summary>

Let T halve an even positive integer and send odd x to (3x+1)/2. For each integer B≥0 start at every integer from 1 to B, run B steps, and retain paths staying at most B at times 0 through B inclusive. Let A\_B be the set of distinct odd final values. Put U(x)=exp(2πi log₂x), P\_B(h)=∑\_{x∈A\_B}U(x)^h. For an integer H≥1 let R\_H consist of integers h from 1 to 2H with H|1−U(3)^h|¹⁰⁰≤1. Prove the equivalence of the following assertions. There is a natural number M such that every positive integer y returning to itself after a positive number of steps satisfies y≤M. The second assertion is that for each real ε&gt;0 there is a natural number N such that ∑\_{h∈R\_H}|P\_B(h)|≤εH for every H≥max(1,N) and every B≥0.

The retained endpoints exhaust the cycles contained in the box. Start by bounding a square sum after multiplication by |1−U(3)^h|. At H equal to the odd endpoint count, a nonnegative kernel tests what must remain in the selected band. Prove both directions or exhibit a situation where exactly one assertion holds. This criterion reduces boundedness of all positive periodic points to a uniform estimate. Taking a limit in one fixed box cannot establish uniformity.

</details>

**如何着手**　有限盒中保留的末点恰好填满盒内整圈。可先控制乘上 |1−U(3)^h| 后的平方和，再在 H 等于奇末点数时，用非负核下界检验剩余频段。需给出双向证明，若某方向有误则应给出一边成立而另一边失败的情形。等价定理把正周期点有界转成一致估计，固定盒的极限不足以完成后者。

**纸面推导**

记 $J_B$ 为保留的全部末点，含偶数。若 $B=0$ 则为空。否则一条保留路径有 $B+1$ 个时刻，落在 $B$ 个可能的值内，必重复。重复段给出一个完全在范围内的周期，末点在该周期上。反过来，任一完全位于 $[1,B]$ 的周期上的点，都可从圈上往前倒数 $B$ 步选取起点。因此 $J_B$ 恰为这些整圈的并，$A_B$ 为其中的奇数。它们随 $B$ 增大而扩大，穷尽相应周期点。

$\alpha=\log_2 3$ 无理，因为正整数幂 $2^p$ 不会等于 $3^q$。任意固定 $L\ge1$ 时，$\min_{1\le h\le L}D(h)>0$，其中 $D(h)=|1-U(3)^h|$。在 $R_H$ 中相异的 $h,h'$ 满足 $D(|h-h'|)\le 2H^{-1/100}$。故 $H$ 充分大时频率间距超过 $L$，从而 $|R_H|\le1+2H/L$。先令 $H$ 趋于无穷，再让 $L$ 增大，得 $|R_H|=o(H)$。若正周期点统一有界，则 $|P_B(h)|\le |A_B|$ 一致有界，故所求小阶成立。

反设周期点无界。一个圈若有 $K$ 次奇步、$A-K$ 次偶步，因每个奇步的倍率至多 2，每个偶步倍率等于 $1/2$，相乘得 $A\le2K$。故 $|J_B|\le 2|A_B|$，可取 $H=|A_B|$ 任意大。对所有有序对 $x,y\in A_B$ 求和非负核 $F_{2H+1}(\log_2 x-\log_2 y)$，该核定义见 [drift-pairs](#drift-pairs)。仅对角就给出 $(2H+1)H$，故
$$H^2+2\sum_{h=1}^{2H}\left(1-\frac h{2H+1}\right)|P_B(h)|^2\ge (2H+1)H.$$
因此正频平方和至少为 $H(H+1)/2$。对 $J_B$ 用前文的整圈无权位移估计，所有 $h\notin R_H$ 且 $1\le h\le2H$ 满足 $D(h)^2>H^{-1/50}$，故这部分平方和至多 $C H^{39/20+1/50}=C H^{197/100}$。充分大时剩余平方和至少 $H^2/4$，于是 $\sum_{h\in R_H}|P_B(h)|\ge H/2$。这与取 $\varepsilon=1/4$ 的一致估计冲突，证明逆向。特别要保留 $B$ 与 $H$ 同时变化的自由。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun n x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) n; let U : ℕ → ℂ := fun x => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((Real.log (x : ℝ) / Real.log 2 : ℝ) : ℂ)); let D : ℕ → ℝ := fun h => ‖1 - (U 3) ^ h‖; let R : ℕ → Finset ℕ := fun H => (Finset.Icc 1 (2 * H)).filter (fun h => (H : ℝ) * D h ^ 100 ≤ 1); let P : Finset ℕ → ℕ → ℂ := fun S h => ∑ y ∈ S, U y ^ h; let A : ℕ → Finset ℕ := fun B => ((((Finset.Icc 1 B).filter (fun y => ∀ i : ℕ, i ≤ B → X i y ≤ B)).image (X B)).filter (fun y => y % 2 = 1)); ((∃ M : ℕ, ∀ y n : ℕ, 1 ≤ y → 0 < n → X n y = y → y ≤ M) ↔ (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ H B : ℕ, 1 ≤ H → N ≤ H → (∑ h ∈ R H, ‖P (A B) h‖) ≤ ε * (H : ℝ))))
~~~

</details>

## drift-grid

**近共振的奇整数表与加权平方和的局限**　数学推导　[L-collatz-drift-grid](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-drift-grid)

令 U(x)=exp(2πi log₂x)，D(h)=|1−U(3)^h|，P(h)=∑\_{x∈S}U(x)^h。证明存在常数 C&gt;0，对无穷多个正整数 N，可选出 N 个互异奇整数构成的集合 S，每个成员在 [N²,2N²) 内。要求 ND(N)¹⁰⁰≤1，|P(N)|≥N/2，且同一个 S 对所有整数 H≥1 均有 ∑\_{h=1}^{2H}D(h)²|P(h)|²≤C H^(5/3)。不要求 S 来自任何周期。

<details><summary>English statement and starting points</summary>

Put U(x)=exp(2πi log₂x), D(h)=|1−U(3)^h| and P(h)=∑\_{x∈S}U(x)^h. Prove that there is a constant C&gt;0 such that for arbitrarily large positive integers N one can find a set S of N distinct odd integers in [N²,2N²) with ND(N)¹⁰⁰≤1 and |P(N)|≥N/2. The same S must satisfy ∑\_{h=1}^{2H}D(h)²|P(h)|²≤C H^(5/3) for all integers H≥1. The set need not come from cycles.

Choose N from rational approximations to log₂3 and move a logarithmic grid to nearby odd integers. Control rounding errors and phase separation in different frequency ranges. The construction needs infinitely many sets with one common constant. A refutation must rule out unbounded families for each constant. Success shows that a stronger mean bound can coexist with a large single frequency. The sets alone cannot disprove an estimate for actual cycles.

</details>

**如何着手**　从 log₂3 的有理逼近选取 N，将对数等距点移至附近的奇数，再按频率大小分别控制取整误差和相位间距。证明须给出无穷多张表和一个共同常数。否定则需排除每个共同常数对应的无界构造。成功将说明强化平均界仍可能留有单频大峰，这类表本身不能推翻真实整圈上的一致估计。

**纸面推导**

$\alpha=\log_2 3$ 无理。把 $0,\alpha,\ldots,Q\alpha$ 的小数部分放进 $Q$ 个等长区间，取同箱两者的序号差，得 $1\le N\le Q$ 且 $\|N\alpha\|_{\mathbb T}\le1/Q\le1/N$。这样的 $N$ 无界，因为任意有限多个正整数的对应距离都有正下界。于是 $D(N)\le2\pi/N$，充分大时 $N\in R_N$。

对 $0\le j<N$，取 $[N^2,2N^2)$ 内最接近 $N^2 2^{j/N}$ 的奇整数 $x_j$，并列任选。误差至多 2，故
$$|\log_2 x_j-2\log_2 N-j/N|\ll N^{-2}.$$
充分大时圆距至少 $1/(2N)$，这些整数互异。设 $P(h)=\sum_j U(x_j)^h$。把 $P(h)$ 与理想等距相位和比较，误差至多 $C h/N$。理想和在 $N\nmid h$ 时为零，在 $N\mid h$ 时模为 $N$。故 $|P(N)|\ge N-O(1)\ge N/2$。又当 $N\mid h$ 时 $D(h)\le(h/N)D(N)\ll h/N^2$，所以在这两种情况下均有 $D(h)|P(h)|\ll h/N$。

若 $H\le N^{3/2}$，平方求和得 $O(H^3/N^2)=O(H^{5/3})$。若 $H>N^{3/2}$，用 [drift-pairs](#drift-pairs) 的分离相位估计和 $D(h)\le2$ 得上界 $O((H+N)N)=O(H^{5/3})$。常数独立于 $H,N$。该构造只要求奇整数表，不要求表是一个整圈的奇点，因而没有给出真实轨道的反例。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let U : ℕ → ℂ := fun x => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((Real.log (x : ℝ) / Real.log 2 : ℝ) : ℂ)); let D : ℕ → ℝ := fun h => ‖1 - (U 3) ^ h‖; let R : ℕ → Finset ℕ := fun H => (Finset.Icc 1 (2 * H)).filter (fun h => (H : ℝ) * D h ^ 100 ≤ 1); let P : Finset ℕ → ℕ → ℂ := fun S h => ∑ y ∈ S, U y ^ h; ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, ∃ N : ℕ, L < N ∧ ∃ S : Finset ℕ, S.card = N ∧ (∀ y ∈ S, N ^ 2 ≤ y ∧ y < 2 * N ^ 2 ∧ y % 2 = 1) ∧ (∀ H : ℕ, 1 ≤ H → (∑ h ∈ Finset.Icc 1 (2 * H), (D h) ^ 2 * ‖P S h‖ ^ 2) ≤ C * (H : ℝ) ^ (5 / 3 : ℝ)) ∧ N ∈ R N ∧ (N : ℝ) / 2 ≤ ‖P S N‖)
~~~

</details>

## drift-ranked

**既约方向按含谷值与重数的权排列**　数学推导　[L-collatz-drift-ranked](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-drift-ranked)

正整数上 T 将偶数减半，将奇数 x 变为 (3x+1)/2。每个周期只按最小点 m 和最短周期 A 计一次。设 K 为一圈奇步数，g=gcd(A,K)，方向 b=(a,k)=(A/g,K/g)，d\_b=a−k log₂3。给定正整数 R 和有限个 k≤R 的周期，各方向权为 u\_b=∑ m^(1/20)g d\_b^(1/20)，求和遍历所取的该方向各圈。从出现的方向任取 n 个相异方向，按权从大到小列为 u₀ 至 u\_{n−1}。证明有统一常数 V&gt;0 使 ∑\_{0≤i&lt;n} i^(19/20)u\_i≤V R^(19/20)，允许 n=0。

<details><summary>English statement and starting points</summary>

On positive integers T halves even x and sends odd x to (3x+1)/2. Count each cycle once by its minimum m and least period A. Write K for the odd step count, g=gcd(A,K), b=(a,k)=(A/g,K/g) and d\_b=a−k log₂3. Given a positive integer R and any finite family of distinct cycles with k≤R, set u\_b=∑ m^(1/20)g d\_b^(1/20) over its cycles of direction b. Choose any n distinct represented directions and arrange their weights in nonincreasing order u₀ through u\_{n−1}. Prove that one constant V&gt;0 works in ∑\_{0≤i&lt;n} i^(19/20)u\_i≤V R^(19/20) for all choices, including n=0.

A convergent reciprocal power sum over periodic points pays for both the minimum and the actual drift. Bound the ordered direction errors from below, then check the effect of pairing the largest weight with the smallest error. Keep all multiplicities in each direction. A counterexample requires the ranked sum divided by R^(19/20) to be unbounded. This controls simultaneous heavy directions. The first weight has coefficient zero and a single exceptional direction still needs separate study.

</details>

**如何着手**　周期点倒数幂和可同时支付谷值与真实漂移。先推导方向误差按升序的下界，再检查把最大权配给最小误差的效果。需保留同向各圈全部倍数，反例要求排序和除以 R 的 19/20 次幂后无界。这个结论可限制多个重方向并存，但第一个权前系数为零，单个异常方向仍须另行研究。

**纸面推导**

每个正周期至少有一次奇步。全圈各步倍率相乘，得
$$0<\Delta=A-K\log_2 3
=\frac1{\ln2}\sum_{\text{奇输入 }x}\ln(1+1/(3x))\le \frac1{3\ln2}\sum_{\text{奇输入 }x} x^{-1}.$$
按最小点及最短周期登记保证相异登记的圈互不相交。记 $s=19/20$，方向 $b=(a,k)$ 的误差 $d_b=a-k\log_2 3=\Delta/g$ 恒正。因 $m\le x$，
$$\sum_b u_b d_b^s=\sum_{\text{圈}} m^{1-s}\Delta\le \frac1{3\ln2}\sum_{x\ {\rm 正周期点}} x^{-s}<\infty.$$
最后一界对所有有限族统一，依据见前文正周期点的计数界。

对所选 $n$ 个方向，将 $d_b$ 重新按升序写成 $d_{(0)},\ldots,d_{(n-1)}$。若两方向不同，既约性使 $|a_i k_j-a_j k_i|=|d_i k_j-d_j k_i|\ge1$。在 $d\le t$ 的方向中，先取 $d/k\le t/R$ 的部分。其 $d/k$ 值间距至少 $1/R^2$，个数至多 $1+Rt$。其余方向的 $k/d$ 值都小于 $R/t$ 且间距至少 $1/t^2$，也至多 $1+Rt$ 个。取 $t=d_{(j)}$ 可知 $j\ge2$ 时 $d_{(j)}\ge(j-1)/(2R)\ge j/(4R)$。$j=1$ 时由两方向的行列式绝对值至多 $R d_{(1)}$ 即得同一界。$j=0$ 只用正性。

把降序 $u_i$ 与升序 $d_{(i)}^s$ 配对只会降低乘积和，因为每次交换同序的两个非负因子之一侧都不增大总和。因此
$$\sum_{i<n} i^s u_i\le (4R)^s\sum_{i<n}d_{(i)}^s u_i\le (4R)^s\sum_b d_b^s u_b.$$
空选取及只选一个方向时左侧为零。$g$ 只在分组中用到，从未假定真实奇步数 $K\le R$。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => X i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; let C : ℕ → ℕ → Prop := fun x A => 0 < x ∧ 0 < A ∧ X A x = x ∧ ∀ j : ℕ, 0 < j → j < A → X j x ≠ x; let a : ℝ := Real.log 3 / Real.log 2; let D : ℕ → ℕ → ℝ := fun A x => (A : ℝ) - a * (W A x : ℝ); let Btm : ℕ → ℕ → Prop := fun x A => C x A ∧ ∀ i < A, x ≤ X i x; let Cy : ℕ × ℕ → Prop := fun z => Btm z.1 z.2; let K : ℕ × ℕ → ℕ := fun z => W z.2 z.1; let d : ℕ × ℕ → ℝ := fun z => D z.2 z.1; let g : ℕ × ℕ → ℕ := fun z => Nat.gcd z.2 (K z); let den : ℕ × ℕ → ℕ := fun z => K z / g z; let num : ℕ × ℕ → ℕ := fun z => z.2 / g z; let dir : ℕ × ℕ → ℕ × ℕ := fun z => (num z, den z); let Wt : Finset (ℕ × ℕ) → (ℕ × ℕ) → ℝ := fun S b => ∑ z ∈ S.filter (fun z => dir z = b), (z.1 : ℝ) ^ (1 / 20 : ℝ) * (g z : ℝ) * (d z / (g z : ℝ)) ^ (1 / 20 : ℝ); ∃ V : ℝ, 0 < V ∧ ∀ R n : ℕ, 0 < R → ∀ S : Finset (ℕ × ℕ), (∀ z ∈ S, Cy z ∧ den z ≤ R) → ∀ f : ℕ → ℕ × ℕ, (∀ i < n, f i ∈ S.image dir) → (∀ i < n, ∀ j < n, i < j → (f i ≠ f j ∧ Wt S (f j) ≤ Wt S (f i))) → (∑ i ∈ Finset.range n, (i : ℝ) ^ (19 / 20 : ℝ) * Wt S (f i)) ≤ V * (R : ℝ) ^ (19 / 20 : ℝ))
~~~

</details>
