# 正周期点的对数相位、整圈检测与误差传播

[全辑索引](../README.md) · [正整数周期的乘性漂移与近共振频率](drift.md)

本页列出数学题面和研究提示。折叠的 Lean 部分是需要证明的命题类型。条件定理只证明显式前提下的结论。

- [权重亏损对奇输入相位平方和的影响](#drift-weighted-boundary)　数学推导
- [有限权重下奇输入的对数圆弧差异](#drift-weighted-arcs)　数学推导
- [约分分母的倍频锁定与旁频振幅](#drift-locking)　数学推导
- [由乘积与半数近似相位矩恢复整圈](#drift-reconstruction)　等价定理
- [整圈的恒定覆盖与圆弧计数的指数积分界](#drift-arc-coverage)　数学推导
- [几乎满足每条奇步方程的有序奇整数表](#drift-rounded-lap)　数学推导
- [少量缺失前驱时被迫出现的近共振峰](#drift-sparse-peak)　数学推导
- [奇输入相位与偶输入倒数相位的统一误差](#drift-reciprocal-transfer)　数学推导
- [真实本原圈的约分分母与漂移能否同时过小](#drift-narrow)　开放问题 · 真值未定

在正整数上取快捷步 $T(2x)=x,\ T(2x+1)=3x+2$，$T^0$ 是恒等。记 $\lg=\log_2$、$\alpha=\lg 3$、$U(x)=\exp(2\pi i\lg x)$ 及 $D(h)=|1-U(3)^h|$。有限集 $S$ 满足 $T(S)=S$ 时，$T$ 在上面是置换，$S$ 是若干个完整圈的并。每个圈以最小点 $m$、最短周期 $A$ 和一周奇输入数 $K$ 登记，$g=\gcd(A,K)$，$k=K/g$。全圈倍率相乘给出
$$\Delta=A-K\alpha=\sum_{x\ {\rm 奇输入}}\lg(1+1/(3x))>0.$$

$F_3$ 指所有正周期点有共同上界。文章中的局部估计与算术检验用于考察假想的大圈应满足什么约束。它们没有断定所有正周期点有界，也没有证明逐点收敛到 1。

## 公共引理

下列证明分别给出有限带权点集的计数界、整圈计数的推论和分离相位的平方和估计。后文各节会注明实际用到哪些引理。

### 带权计数

正整数上，T 把偶数减半，把奇数 x 送到 (3x+1)/2。取任意有限正整数集 S，在 S 上给每点赋予区间 [0,1] 内的实权重 f。每个 y∈S 的亏损是 f(y) 减去 S 中所有满足 T(x)=y 的 x 的权重之和后与 0 取较大者。令 D 为这些亏损之和。证明存在统一的实数 r>1 和 C>0，满足 r²⁰<2¹⁹，且对每个整数 t≥0，S 中不超过 2ᵗ 的点的权重之和至多 Crᵗ+t(t+1)D/2。S 中的点无需周期性。

令 $\mu(E)=\sum_{x\in S\cap E} f(x)$，$E$ 为任意正整数子集。有限测度的总量在取整个空间的原像时不变，故
$$
\mu(T^{-1}E)-\mu(E)=\mu(E^c)-\mu(T^{-1}E^c)\le D.
$$
最后一步先对 $S\cap E^c$ 的每个靶点聚合所有入边并取正部。$E^c\setminus S$ 的入边只产生非正项。迭代得 $\mu(T^{-t}E)\le\mu(E)+tD$。

写 $w_t(x)$ 为前 $t$ 步的奇输入数。令 $z=12/7$。$1\le x\le 2^{t-1}$ 时，配对的 $x$ 和 $x+2^{t-1}$ 在前 $t-1$ 个输入上奇偶相同。在第 $i$ 次迭代后，两值之差为 $2^{t-1-i}3^{w_i(x)}$，适用至 $i=t-1$，故最后一个输入奇偶相反。逐对归纳得
$\sum_{1\le x\le 2^t}z^{w_t(x)}=(1+z)^t$，零步基值为 1。因 $3^{147}<2^{233}$，若 $2^t<4\cdot3^{w_t(x)}$，则 $3^{w_t(x)+2}>2^t\ge 3^{147t/233}$。这样的起点至多 $z^2 r^t\le4r^t$ 个，其中 $r=(1+z)z^{-147/233}$。整数比较
$$
7^{86}12^{147}<19^{233},\qquad
19^{4660}<2^{4427}(7^{86}12^{147})^{20}
$$
给出 $r>1$ 和 $r^{20}<2^{19}$。

令 $N_t=\mu([1,2^t])$。逐步乘 2 展开得 $2^t T^t x\le3^{w_t(x)}(x+2^t-1)$，因为第 $i$ 步若有加项，至多贡献 $2^i3^{w_t(x)}$。对 $t\ge1$，区间里除上述例外外都有 $T^t x\le 2^{t-1}$。每个例外权重至多 1，所以
$N_t\le N_{t-1}+tD+4r^t$。从 $N_0\le1$ 求和即可取 $C=1+4r/(r-1)$。

### 整圈上的推论

取全体正周期点中不超过 $2^t$ 的点数 $p_t$。对含这些点的有限整圈并赋权 1，上一节的亏损为零，故 $p_t\ll r^t$。由于 $r<2^{19/20}$ 严格，按二倍区间求和得 $\sum_{x\ {\rm 正周期点}}x^{-19/20}<\infty$。

### 相邻真数的分离估计

令 U(x)=exp(2πi log₂x)。证明存在绝对常数 C>0，使任意正整数 H,Y，任意由 Y≤x<2Y 内的整数组成的集合 S 和任意复数权 a_x 都满足 ∑_{h=1}^{2H}|∑_{x∈S} a_x(U(3x+1)^h−U(3x)^h)|²≤C(H+Y)min(1,H/Y)²∑_{x∈S}|a_x|²。对 S 无奇偶或迭代条件。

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

## drift-weighted-boundary

**权重亏损对奇输入相位平方和的影响**　数学推导　[L-collatz-drift-weighted-boundary](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-drift-weighted-boundary)

正整数上，T 将偶数减半，将奇数 x 变为 (3x+1)/2。取任意有限正整数集 S，赋权 0≤f(x)≤1，集外权为零。令 B 为对 y∈S 求和的 max(0,f(y)−∑\_{T(x)=y} f(x))，O 为 S 内的奇数集合。置 U(x)=exp(2πi log₂x)，D(h)=|1−U(3)^h| 及 P(h)=∑\_{x∈O}f(x)U(x)^h。证明有统一常数 C&gt;0，使每个整数 H≥1 都满足 ∑\_{h=1}^{2H}D(h)²|P(h)|²≤C(H^(39/20)+HB²)。

<details><summary>English statement and starting points</summary>

On positive integers T halves even x and sends odd x to (3x+1)/2. Give any finite set S of positive integers weights 0≤f(x)≤1 and take zero weight elsewhere. Let B be the sum over y∈S of max(0,f(y)−∑\_{T(x)=y} f(x)). Let O be the odd members of S. Set U(x)=exp(2πi log₂x), D(h)=|1−U(3)^h| and P(h)=∑\_{x∈O}f(x)U(x)^h. Prove that an absolute C&gt;0 gives ∑\_{h=1}^{2H}D(h)²|P(h)|²≤C(H^(39/20)+HB²) for every integer H≥1 and all such data.

For an invariant set the displacement is a difference of logarithmic phases of 3x and 3x+1. With finite weights one also sees the change in mass after one step. First calculate the total variation of this change, then estimate each dyadic interval and absorb the mixed term even for small deficits. The result extends a spectral test from cycles to finite paths. A refutation must make the ratio to the proposed expression unbounded. Endpoint counts alone can miss excess weight where paths merge.

</details>

**如何着手**　整圈置换下，位移可写成 3x 与 3x+1 两列对数相位的差。有限带权集合会多出一次推送前后的质量差。先核算这一差的绝对值总量，再逐个二倍区间求平方和，检查权重亏损很小时怎样吸收交叉项。成功可把整圈的频率检验移到有限开弧上，反驳则要使左边除以括号内的量后无界。只估首末端而忽略轨道合流时的重复权重还不够。

**纸面推导**

以 $\mu=\sum_{x\in S}f(x)\delta_x$ 表示有限质量，集外权为零。记向前移动一步的质量为 $T_*\mu$，其在 $y$ 的权等于所有前驱权之和。两测度等质量，且 $\mu-T_*\mu$ 的正部总量为 $B$，故其绝对值总量为 $2B$。对测试函数 $U(x)^h$ 作差，偶步相位不变，得到
$$(1-U(3)^h)P(h)=\sum_{x\in O}f(x)(U(3x+1)^h-U(3x)^h)+e_h,\qquad |e_h|\le2B.$$
总误差在 $1\le h\le2H$ 上的欧氏范数至多 $2\sqrt{2H}B$。

在二倍区间 $Y=2^j\le x<2Y$ 内，由带权计数引理及 $f^2\le f$，
$$\sum f(x)^2\ll Y^{19/20}+(1+j)^2 B.$$
这里计数引理中的亏损记作 $D$，在本题对应 $B$。把同一段的相位差向量取欧氏范数，用相邻真数的分离估计得
$$\ll\sqrt{H+Y}\min(1,H/Y)\bigl(Y^{19/40}+(1+j)\sqrt B\bigr).$$
对 $Y\le H$ 的段求和，主项为 $O(H^{39/40})$，额外部分为 $O(\sqrt{HB}(1+\ln H)^2)$。对 $Y>H$，主项按 $H Y^{-1/40}$ 求和，额外部分按 $H(1+j)\sqrt{B/Y}$ 求和，两部分都不超过前面同阶界。三角不等式后平方，总上界为
$$O(H^{39/20}+HB(1+\ln H)^4+HB^2).$$
最后用 $2B(1+\ln H)^4\le B^2+(1+\ln H)^8$ 和 $(1+\ln H)^8\ll H^{19/20}$ 即得。若取若干输入互异的前向段，权取 1，则除每段首点以外的输入都有来自本集的前驱，故 $B$ 至多为段数。

附用引理

正整数上，T 把偶数减半，把奇数 x 送到 (3x+1)/2。取任意有限正整数集 S，在 S 上给每点赋予区间 [0,1] 内的实权重 f。每个 y∈S 的亏损是 f(y) 减去 S 中所有满足 T(x)=y 的 x 的权重之和后与 0 取较大者。令 D 为这些亏损之和。证明存在统一的实数 r>1 和 C>0，满足 r²⁰<2¹⁹，且对每个整数 t≥0，S 中不超过 2ᵗ 的点的权重之和至多 Crᵗ+t(t+1)D/2。S 中的点无需周期性。

令 $\mu(E)=\sum_{x\in S\cap E} f(x)$，$E$ 为任意正整数子集。有限测度的总量在取整个空间的原像时不变，故
$$
\mu(T^{-1}E)-\mu(E)=\mu(E^c)-\mu(T^{-1}E^c)\le D.
$$
最后一步先对 $S\cap E^c$ 的每个靶点聚合所有入边并取正部。$E^c\setminus S$ 的入边只产生非正项。迭代得 $\mu(T^{-t}E)\le\mu(E)+tD$。

写 $w_t(x)$ 为前 $t$ 步的奇输入数。令 $z=12/7$。$1\le x\le 2^{t-1}$ 时，配对的 $x$ 和 $x+2^{t-1}$ 在前 $t-1$ 个输入上奇偶相同。在第 $i$ 次迭代后，两值之差为 $2^{t-1-i}3^{w_i(x)}$，适用至 $i=t-1$，故最后一个输入奇偶相反。逐对归纳得
$\sum_{1\le x\le 2^t}z^{w_t(x)}=(1+z)^t$，零步基值为 1。因 $3^{147}<2^{233}$，若 $2^t<4\cdot3^{w_t(x)}$，则 $3^{w_t(x)+2}>2^t\ge 3^{147t/233}$。这样的起点至多 $z^2 r^t\le4r^t$ 个，其中 $r=(1+z)z^{-147/233}$。整数比较
$$
7^{86}12^{147}<19^{233},\qquad
19^{4660}<2^{4427}(7^{86}12^{147})^{20}
$$
给出 $r>1$ 和 $r^{20}<2^{19}$。

令 $N_t=\mu([1,2^t])$。逐步乘 2 展开得 $2^t T^t x\le3^{w_t(x)}(x+2^t-1)$，因为第 $i$ 步若有加项，至多贡献 $2^i3^{w_t(x)}$。对 $t\ge1$，区间里除上述例外外都有 $T^t x\le 2^{t-1}$。每个例外权重至多 1，所以
$N_t\le N_{t-1}+tD+4r^t$。从 $N_0\le1$ 求和即可取 $C=1+4r/(r-1)$。

令 U(x)=exp(2πi log₂x)。证明存在绝对常数 C>0，使任意正整数 H,Y，任意由 Y≤x<2Y 内的整数组成的集合 S 和任意复数权 a_x 都满足 ∑_{h=1}^{2H}|∑_{x∈S} a_x(U(3x+1)^h−U(3x)^h)|²≤C(H+Y)min(1,H/Y)²∑_{x∈S}|a_x|²。对 S 无奇偶或迭代条件。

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
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let U : ℕ → ℂ := fun x => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((Real.log (x : ℝ) / Real.log 2 : ℝ) : ℂ)); let D : ℕ → ℝ := fun h => ‖1 - (U 3) ^ h‖; ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ℕ) (f : ℕ → ℝ), (∀ x ∈ S, 0 < x ∧ 0 ≤ f x ∧ f x ≤ 1) → (let B : ℝ := ∑ y ∈ S, max (0 : ℝ) (f y - ∑ x ∈ S.filter (fun x => T x = y), f x); let O : Finset ℕ := S.filter (fun x => x % 2 = 1); ∀ H : ℕ, 0 < H → (∑ h ∈ Finset.Icc 1 (2 * H), D h ^ 2 * ‖∑ x ∈ O, (f x : ℂ) * U x ^ h‖ ^ 2) ≤ C * ((H : ℝ) ^ (39 / 20 : ℝ) + (H : ℝ) * B ^ 2)))
~~~

</details>

## drift-weighted-arcs

**有限权重下奇输入的对数圆弧差异**　数学推导　[L-collatz-drift-weighted-arcs](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-drift-weighted-arcs)

正整数上，T 将偶数减半，将奇数 x 变为 (3x+1)/2。取任意有限正整数集 S，赋权 0≤f(x)≤1，集外权为零。令 B 为对 y∈S 求和的 max(0,f(y)−∑\_{T(x)=y} f(x))，O 为 S 内的奇数集合。置 A=∑\_{x∈O} f(x)。对实数 a 和 0≤u≤1，令 V 为 O 中 log₂x−a 的小数部分小于 u 的各 x 的权之和。证明存在绝对常数 C&gt;0，使所有这些选择都满足 |V−uA| ln(2+A/(1+B))≤CA。允许 A 为零和任意平移的半开圆弧。

<details><summary>English statement and starting points</summary>

On positive integers T halves even x and sends odd x to (3x+1)/2. Give any finite set S of positive integers weights 0≤f(x)≤1 and take zero weight elsewhere. Let B be the sum over y∈S of max(0,f(y)−∑\_{T(x)=y} f(x)). Let O be the odd members of S. Put A=∑\_{x∈O} f(x). For a real a and 0≤u≤1 let V sum the weights in O where the fractional part of log₂x−a is less than u. Prove that one absolute C&gt;0 gives |V−uA| ln(2+A/(1+B))≤CA for all choices. This includes zero mass and every translate of the half-open arc.

One step preserves even phases and adds a fixed rotation plus a positive correction at odd inputs. Estimate the effect on a continuous arc indicator with a linear transition. Compare repeated rotations with an equally spaced grid using a rational approximation. Prove a constant uniform over weights and arcs or obtain an unbounded ratio to A on positive mass data. A single cycle does not cover merging paths with weights. Macroscopic distribution still leaves individual resonances undecided.

</details>

**如何着手**　一步迭代在偶输入处保留对数相位，在奇输入处给固定转角及一个正校正。先以带线性过渡的圆弧指示函数计算一次移动的误差，再取合适的有理转角，把若干次移动的平均和等距点列比较。要证对所有权重和圆弧通用的常数，推翻则需正质量数据使左边除以 A 后无界。只处理一条整圈尚未覆盖带权合流的情形，宏观分布也不决定单频共振。

**纸面推导**

令 $\nu$ 为奇输入相位 $\lg x\bmod 1$ 上权为 $f(x)$ 的测度，质量 $A$。若 $A=0$，两边都为零。记 $R=A/(1+B)$。有界 $R$ 只需误差至多 $A$，下设 $R$ 充分大。

对任一值域在 $[0,1]$、圆周上 Lipschitz 常数为 $1/\delta$ 的函数 $F$，比较所有输入在一步前后的函数和。所有输入的原测度与前移测度等质量，差的正部为 $B$，故测试值之差至多 $B$。偶步相位不变。奇步相位平移 $\alpha=\lg3$ 后，另有一项不超过 $1/(3x\ln 2)$。于是
$$\left|\int F(t+\alpha)\,d\nu(t)-\int F(t)\,d\nu(t)\right|\ll B+\delta^{-1}\ln(2+A).$$
这里 $\sum_{x\in O} f(x)/x\ll\ln(2+A)$，因为 $x\le 1+A$ 时可按调和级数估计，较大的项合计至多 $A/(1+A)$。此式对任何平移后的 $F$ 仍成立。

取 $N=\lfloor\sqrt R\rfloor$。把 $0,\alpha,\ldots,N\alpha$ 的小数部分分入 $N$ 个等长区间，取同区间下标之差，分数约分后得到互素 $p,q$ 满足 $1\le q\le N$ 和 $|q\alpha-p|\le1/N$。因 $3^q$ 与 $2^p$ 为不同正整数，最大者不超过 $2\cdot 3^q$，取对数给出 $1/N\ge|q\alpha-p|\ge1/(2\cdot3^q\ln2)$。故 $q\gg\ln R$。

给定长 $u$ 的半开圆弧 $I$，令 $F$ 在闭包上为 1，向外按距离线性下降至 0，过渡宽度 $\delta=1/\ln R$。空弧与整圆直接满足，故可取 $0<u<1$。将上式迭代 $j$ 次并对 $0\le j<q$ 平均，得到
$$\nu(I)\le \int\frac1q\sum_{j<q}F(t+j\alpha)d\nu(t)+O\bigl(q(B+\delta^{-1}\ln(2+A))\bigr).$$
$F(t+j\alpha)$ 非零时，$t+jp/q$ 距原弧至多 $\delta+1/N$。每个 $t$ 的这列有理点等距分布，故被积平均至多 $u+2\delta+2/N+2/q$。又 $A=(1+B)R$，$\ln(2+A)\le \ln(2+R)+\ln(1+B)\le\ln(2+R)+B$，所以总迭代误差除以 $A$ 至多常数倍 $(\ln R)^2/\sqrt R\ll1/\ln R$。得到 $\nu(I)\le uA+O(A/\ln(2+R))$，对补弧应用同一估计得下界。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let L : ℕ → ℝ := fun x => Real.log (x : ℝ) / Real.log 2; ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ℕ) (f : ℕ → ℝ), (∀ x ∈ S, 0 < x ∧ 0 ≤ f x ∧ f x ≤ 1) → (let B : ℝ := ∑ y ∈ S, max (0 : ℝ) (f y - ∑ x ∈ S.filter (fun x => T x = y), f x); let O : Finset ℕ := S.filter (fun x => x % 2 = 1); let A : ℝ := ∑ x ∈ O, f x; ∀ a u : ℝ, 0 ≤ u → u ≤ 1 → |(∑ x ∈ O.filter (fun x => Int.fract (L x - a) < u), f x) - u * A| * Real.log (2 + A / (1 + B)) ≤ C * A))
~~~

</details>

## drift-locking

**约分分母的倍频锁定与旁频振幅**　数学推导　[L-collatz-drift-locking](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-drift-locking)

正整数上，T 将偶数减半，将奇数 x 变为 (3x+1)/2。任取正本原圈，A 为最短正返回时间，K 为这 A 步的奇输入数，Δ=A−K log₂3，k=K/gcd(A,K)。令 P(h) 为一圈各奇输入 y 上 exp(2πi h log₂ y) 之和。证明对每个正整数 h，若 k 整除 h 且 hΔ≤1/2，则 |P(h)|≥K cos(πhΔ)。若 k 不整除 h，则 |P(h)|≤πhKΔ。允许从圈上任意一点开始登记。

<details><summary>English statement and starting points</summary>

On positive integers T halves even x and sends odd x to (3x+1)/2. Consider a positive cycle of least period A. Write K for its odd input count over one lap, Δ=A−K log₂3 and k=K/gcd(A,K). Let P(h) be the sum of exp(2πi h log₂ y) over odd inputs y in one lap. For every integer h≥1, prove that if k divides h and hΔ≤1/2 then |P(h)|≥K cos(πhΔ), and if k does not divide h then |P(h)|≤πhKΔ. The cycle may be based at any of its points.

The positive logarithmic corrections sum to Δ. Order the odd inputs and compare their phases with a rational grid of step A/K. Bound the spread of the cumulative errors before removing a common rotation. Examine projections at multiples and the geometric sum at other frequencies. Both branches are required and either can be refuted only with a genuine cycle and a qualifying h. This tests the spectrum of a low drift cycle while leaving cancellation between cycles possible.

</details>

**如何着手**　全圈对数校正均为正，和等于 Δ。先按奇输入的次序比较实际相位与步长 A/K 的有理网格，再研究所有累积误差之间的最大距离。扣除一个公共转角后，分别检查倍频处的投影和其他频率的几何和。须同时交出两个分支，否定任一分支都需真实周期与符合条件的 h。结论可检验小漂移圈的频率形状，不能据此排除不同圈相互抵消。

**纸面推导**

正圈不可能全为偶步，故 $K>0$。按时间次序列奇输入 $y_0,\ldots,y_{K-1}$。令 $c_j=\lg(1+1/(3y_j))$，$C_j=\sum_{t<j}c_t$。逐步取对数并忽略整数得
$$\lg y_j\equiv\lg y_0+j\alpha+C_j=\lg y_0+jA/K+e_j\pmod1,\qquad e_j=C_j-j\Delta/K.$$
全圈倍率乘积给 $C_K=\Delta>0$，所以若 $i<j$，$C_j-C_i$ 与 $(j-i)\Delta/K$ 均在 $[0,\Delta]$ 内，故 $|e_i-e_j|\le\Delta$。取所有 $e_j$ 的最大值与最小值的中点 $b$，则 $|e_j-b|\le\Delta/2$。

除去公共相位 $\exp(2\pi i h(\lg y_0+b))$ 后，第 $j$ 项为 $\exp(2\pi i h j A/K)$ 乘一个辐角绝对值至多 $\pi h\Delta$ 的因子。若 $k\mid h$，前一项恒为 1，且在 $h\Delta\le1/2$ 下实部都至少是 $\cos(\pi h\Delta)$。若 $k\nmid h$，前一列是公比不为 1 的完整几何和，和为零。因子与 1 的距离至多 $\pi h\Delta$，逐项求和得到另一侧。$K=1$ 时没有非倍频分支。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => X i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; let C : ℕ → ℕ → Prop := fun x A => 0 < x ∧ 0 < A ∧ X A x = x ∧ ∀ j : ℕ, 0 < j → j < A → X j x ≠ x; let a : ℝ := Real.log 3 / Real.log 2; let D : ℕ → ℕ → ℝ := fun A x => (A : ℝ) - a * (W A x : ℝ); let U : ℕ → ℂ := fun x => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((Real.log (x : ℝ) / Real.log 2 : ℝ) : ℂ)); ∀ x A : ℕ, C x A → ∀ h : ℕ, 0 < h → (let k := W A x / Nat.gcd A (W A x); let v : ℝ := (h : ℝ) * D A x; let P : ℂ := ∑ i ∈ O A x, U (X i x) ^ h; ((k ∣ h) → v ≤ 1 / 2 → (W A x : ℝ) * Real.cos (Real.pi * v) ≤ ‖P‖) ∧ ((¬k ∣ h) → ‖P‖ ≤ Real.pi * v * (W A x : ℝ))))
~~~

</details>

## drift-reconstruction

**由乘积与半数近似相位矩恢复整圈**　等价定理　[L-collatz-drift-reconstruction](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-drift-reconstruction)

取正整数 M 和由不超过 M 的正奇整数构成的任意有限集 S，记 n=|S|，U(x)=exp(2πi log₂x)。证明以下两项等价。第一，对每个 y∈S，存在 x∈S 及正整数 j 使 3x+1=2ʲy。第二，有自然数 a 使 ∏\_{x∈S}(3x+1)=2ᵃ∏\_{x∈S}x，且每个满足 1≤2h≤n 的正整数 h 都有 (64M²)ⁿ|∑\_{x∈S}(U(3x+1)^h−U(x)^h)|≤1。允许 S 为空。

<details><summary>English statement and starting points</summary>

Take a positive integer M and any finite set S of positive odd integers at most M. Write n=|S| and U(x)=exp(2πi log₂x). Prove the equivalence of two assertions. First, for every y∈S there are x∈S and a positive integer j with 3x+1=2ʲy. Second, there is a natural a with ∏\_{x∈S}(3x+1)=2ᵃ∏\_{x∈S}x, and every positive integer h with 2h≤n satisfies (64M²)ⁿ|∑\_{x∈S}(U(3x+1)^h−U(x)^h)|≤1. The set may be empty.

On a closed set of odd inputs removing all factors of two from 3x+1 gives a permutation. For the converse form two monic polynomials from the phases. Recover their first coefficients from power sums and use conjugation on the unit circle for the others. Compare the error with phase separation for distinct odd integers. Prove the stated tolerance or separate the two assertions on specific data. Exact moments alone do not settle the approximate test. The criterion does not exclude large cycles.

</details>

**如何着手**　对真正闭合的奇输入集，移除 3x+1 的所有二因子得到一个置换。逆向可把两批相位做成两个首一多项式。先由幂和恢复前半系数，再用单位圆上的共轭关系估计其余系数。最后需要与不同奇整数的相位间距比较。证明须保留明确容差，反例须使两条件恰有一项成立。零误差版还不能检验近似数据，判据本身也不排除大圈。

**纸面推导**

令 $F(x)$ 为 $3x+1$ 的奇数部分。左侧表示 $F(S)$ 包含 $S$，有限基数迫使 $F$ 是 $S$ 的置换。逐项相乘给出积等式，且移除二次幂不改变 $U$，所以每个频率上的差都为零。空集由空积为 1 直接处理。

反向设 $n\ge1$。取两列模长为 1 的复数 $z_x=U(x)$，$w_x=U(3x+1)=U(F(x))$。写 $p_h$ 为一列的第 $h$ 次幂和，$e_j$ 为第 $j$ 个基本对称和，$e_0=1$。两个积相差二的整数次幂，故两列 $e_n$ 相等。记 $\epsilon=(64M^2)^{-n}$。前 $\lfloor n/2\rfloor$ 阶幂和误差都至多 $\epsilon$。有
$$j e_j=\sum_{h=1}^j(-1)^{h-1}p_h e_{j-h}.$$
确实，对 $G(t)=\prod_x(1+z_xt)$，由乘积求导展开 $G'(t)=G(t)\sum_x z_x/(1+z_xt)$，形式幂级数逐项比较即得，另一列相同。

设 $\delta_j$ 为两列第 $j$ 个对称和的差的模。因 $|p_h|\le n$、$|e_j|\le 2^n$，前半段满足 $\delta_j\le n\max_{i<j}\delta_i+2^n\epsilon$。由 $\delta_0=0$ 归纳得 $\delta_j\le2^n(n+1)^j\epsilon$。单位圆上取补集给 $e_{n-j}=e_n\overline{e_j}$，故全部差至多 $2^n(n+1)^n\epsilon$。将两列对应的首一多项式相减，在任一 $z_x$ 处计算，有
$$\left|\prod_{y\in S}(z_x-w_y)\right|\le n2^n(n+1)^n\epsilon\le (8M)^n\epsilon=(8M)^{-n},$$
其中 $n\le M$ 且 $n\le2^n$。

若正奇整数 $a,b\le4M$ 不同，将较小者乘以二的非负整数次幂，使两者的对数差为圆周最短距离。调整后它们至多 $8M$，仍是两个不同整数。因此圆距至少 $1/(8M\ln2)$，弦长至少为圆距的 4 倍，尤其超过 $1/(4M)$。所有 $x,F(y)$ 都是这个范围的奇整数。若 $x$ 不在 $F(S)$，上方乘积的模就大于 $(4M)^{-n}$，矛盾。由此得到左侧。$n=1$ 时没有正频率测试，积等式已经足够。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let U : ℕ → ℂ := fun x => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((Real.log (x : ℝ) / Real.log 2 : ℝ) : ℂ)); ∀ (M : ℕ) (S : Finset ℕ), 0 < M → (∀ x ∈ S, 0 < x ∧ x ≤ M ∧ x % 2 = 1) → (let n := S.card; ((∀ y ∈ S, ∃ x ∈ S, ∃ j : ℕ, 0 < j ∧ 3 * x + 1 = 2 ^ j * y) ↔ ((∃ a : ℕ, (∏ x ∈ S, (3 * x + 1)) = 2 ^ a * (∏ x ∈ S, x)) ∧ (∀ h : ℕ, 0 < h → 2 * h ≤ n → (64 * (M : ℝ) ^ 2) ^ n * ‖∑ x ∈ S, ((U (3 * x + 1)) ^ h - (U x) ^ h)‖ ≤ 1)))))
~~~

</details>

## drift-arc-coverage

**整圈的恒定覆盖与圆弧计数的指数积分界**　数学推导　[L-collatz-drift-arc-coverage](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-drift-arc-coverage)

正整数上，T 将偶数减半，将奇数 x 变为 (3x+1)/2。取任意有限正整数集 S 满足 T(S)=S，O 为其中奇数。圆周长为 1，弧都按正向取左闭右开，记 lg=log₂。每个 x∈O 给出两条弧，第一条起于 lg x，长 lg3−1，第二条从 lg(3x) 到 lg(3x+1)，均投影到圆周。V(a)、W(a) 分别数两类弧覆盖 a 的次数。证明每点都有 V+W=|S|−|O|，且存在统一 C&gt;0，满足 ∫exp(W/100)≤C，并对 |b|≤1/2 有 ∫(exp(|V(a+b)−V(a)|/100)−1) da≤C|b|^(1/20)。两积分均取 0 到 1。

<details><summary>English statement and starting points</summary>

On positive integers T halves even x and sends odd x to (3x+1)/2. Take any finite set S of positive integers with T(S)=S and let O be its odd members. Use a circle of length 1 with positively oriented arcs closed on the left and open on the right. Write lg=log₂. Each x∈O gives a first arc from lg x of length lg3−1 and a second arc from lg(3x) to lg(3x+1), projected to the circle. Let V(a) and W(a) be the respective coverage counts. Prove that V+W=|S|−|O| everywhere and that one absolute C&gt;0 gives ∫exp(W/100)≤C and ∫(exp(|V(a+b)−V(a)|/100)−1) da≤C|b|^(1/20) whenever |b|≤1/2. Both integrals run from 0 to 1.

Dividing by two after an odd step preserves the circular phase, so complete arcs concatenate along each cycle. Compute the total length and sort correction arcs into dyadic intervals. Small translations give two bounds on the length affected at each scale. Account for many scales changing together. Include seam points and uniform exponential constants, or violate the identity or a normalized bound. A second moment alone cannot control every higher moment.

</details>

**如何着手**　奇步后再除二不改变圆周相位，完整弧可以沿真实圈首尾相接。先求每圈总长度，再按奇输入所在的二倍区间拆开较短的校正弧。小平移在不同尺度下有两种长度上界，需检查很多层同时变化的代价。证明应含接缝和统一指数常数，反驳须给出覆盖恒等式失效或归一化积分无界。单个平方矩尚不能控制所有高次偏差。

**纸面推导**

沿每个完整圈，当前奇输入 $x$ 到下一奇输入所走的二进除法只贡献整数，因此从 $\lg x$ 画正向弧，长度
$$\ell_x=\lg 3-1+\lg(1+1/(3x))\in(0,1],$$
终点就是下一奇输入的相位。把各弧依次拼接到实轴上。长度之和为 $K(\lg3-1)+\Delta=A-K$。投影回圆周后，每点恰被覆盖 $A-K$ 次，首闭尾开在接缝处也成立。前段长 $\lg3-1$，后段从 $\lg(3x)$ 延至 $\lg(3x+1)$。逐圈相加即给 $V+W=|S|-|O|$。

令 $W_j$ 为校正弧中 $Y=2^j\le x<2Y$ 的贡献。区间 $[3x,3x+1)$ 两两不交且包含在 $[3Y,6Y)$，所以取对数模 1 后仍不交，$W_j$ 只取 0 或 1。由正周期点计数，该层至多 $O(Y^{19/20})$ 条弧，每条长度 $O(1/Y)$。故 $W_j$ 的支撑长度至多 $C_0 2^{-j/20}$。若 $W\ge l\ge1$，至少有一层 $j\ge l-1$ 非零，测度至多 $C_1 2^{-l/20}$。按整数高度求和，因 $1/100<(\ln2)/20$，得到第一条积分界。

设 $0<\rho=|b|\le1/2$，$J=\lfloor\lg(1/\rho)\rfloor$。对任一层，$W_j(a+b)-W_j(a)$ 的绝对值至多 1。它非零的集合长度由每条弧平移的对称差估计，至多
$$C_2 Y^{19/20}\min(\rho,Y^{-1})\le C_3\rho^{1/20}2^{-|j-J|/20}.$$
$Z=|V(a+b)-V(a)|=|W(a+b)-W(a)|$。当 $Z\ge l\ge1$ 时，至少有 $l$ 个相异层变化，故至少一个满足 $|j-J|\ge(l-1)/2$。对这些层求和，得到 $\Pr(Z\ge l)\le C_4\rho^{1/20}2^{-l/40}$。因为 $1/100<(\ln2)/40$，按 $l\ge1$ 累加 $e^{l/100}\Pr(Z\ge l)$ 即得第二界。$b=0$ 时被积函数恒为零。上述函数都是有限个半开弧的阶梯函数，所有积分都存在。

附用引理

以下写 $\alpha=\log_2 3$，$s=19/20$。先证明一个会反复用到的已知估计。正周期点中不超过 $2^t$ 的个数 $p_t$ 满足 $p_t\le c r^t$，其中 $1<r<2^s$。

设 $w_t(x)$ 计前 $t$ 步的奇输入，$\lambda=12/7$。对 $1\le x\le2^t$，从 $x$ 与 $x+2^t$ 出发，在第 $i\le t$ 步的差为 $2^{t-i}3^{w_i(x)}$。在 $i<t$ 时差为偶数，两者走同一分支，从而归纳成立。第 $t$ 步差为奇数，接下来的输入奇偶相反，故
$$\sum_{x=1}^{2^t}\lambda^{w_t(x)}=(1+\lambda)^t.$$
由 $3^{147}<2^{233}$，若 $2^t<4\cdot3^{w_t(x)}$，则 $w_t(x)+2>147t/233$。这种输入至多 $\lambda^2 r^t\le4r^t$ 个，其中 $r=(1+\lambda)\lambda^{-147/233}$，显然 $r>1$，而 $r^{20}<2^{19}$ 等价于可直接乘方核实的整数不等式 $19^{4660}<2^{4427}7^{1720}12^{2940}$。

对其余输入，逐步展开 $2^tT^t x$，每个奇步的加一项至多贡献 $2^i3^{w_t(x)}$，故
$$2^tT^t x\le3^{w_t(x)}(x+2^t-1)\le 2^t\cdot 2^{t-1}\quad(t\ge1).$$
$T^t$ 在正周期点上单射，因为碰撞后可再迭代至两个周期的公倍数。于是 $p_t\le p_{t-1}+4r^t$，从 $p_0\le1$ 得所称估计。特别地，每个 $Y=2^j$ 上，$[Y,2Y)$ 内正周期点至多 $c'Y^s$ 个。由于 $r<2^s$ 严格，按这些区间求和还得 $\sum_{x\ {\rm 正周期点}} x^{-s}<\infty$。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let L : ℕ → ℝ := fun x => Real.log (x : ℝ) / Real.log 2; let W : Finset ℕ → ℝ → ℝ := fun O a => ((O.filter (fun x => Int.fract (a - L (3 * x)) < L (3 * x + 1) - L (3 * x))).card : ℝ); ∃ C : ℝ, 0 < C ∧ ∀ S : Finset ℕ, (∀ x ∈ S, 0 < x) → S.image T = S → (let O := S.filter (fun x => x % 2 = 1); let V : ℝ → ℝ := fun a => ((O.filter (fun x => Int.fract (a - L x) < L 3 - 1)).card : ℝ); (∀ a : ℝ, V a + W O a = (S.card : ℝ) - (O.card : ℝ)) ∧ (∫ a in (0 : ℝ)..1, Real.exp (W O a / 100)) ≤ C ∧ (∀ b : ℝ, |b| ≤ 1 / 2 → (∫ a in (0 : ℝ)..1, (Real.exp (|V (a + b) - V a| / 100) - 1)) ≤ C * |b| ^ (1 / 20 : ℝ))))
~~~

</details>

## drift-rounded-lap

**几乎满足每条奇步方程的有序奇整数表**　数学推导　[L-collatz-drift-rounded-lap](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-drift-rounded-lap)

记 lg=log₂。证明有统一常数 C≥1，存在任意大的正整数 K 及与它互素的 K&lt;A&lt;2K，使 d=A−K lg3 满足 0&lt;d&lt;1/K。可取严格递增的正奇数 x₀ 至 x\_{K−1}，使 K/C≤d x₀≤CK，所有 i 都有 |lg(xᵢ/x₀)−i/K|≤Cd/K，且 |∑ᵢ lg(1+1/(3xᵢ))−d|≤Cd²/K。令 j 为 i+A 除以 K 的余数，b 为商。还须每条边满足 |3xᵢ+1−2ᵇxⱼ|≤C，且至少一条边两侧不相等。

<details><summary>English statement and starting points</summary>

Write lg=log₂. Prove that for an absolute C≥1 there are arbitrarily large positive K and integers A coprime to K with K&lt;A&lt;2K and 0&lt;d=A−K lg3&lt;1/K. Find strictly increasing positive odd integers x₀ through x\_{K−1} such that K/C≤d x₀≤CK, |lg(xᵢ/x₀)−i/K|≤Cd/K at each index, and |∑ᵢ lg(1+1/(3xᵢ))−d|≤Cd²/K. For every i let j and b be the remainder and quotient of i+A upon division by K. Require |3xᵢ+1−2ᵇxⱼ|≤C everywhere with at least one nonzero residual.

Use an upper rational approximation to log₂3 to determine a cyclic permutation. Set the scale by a continuous grid and its reciprocal sum. Check the total correction and every edge after rounding, including at least one mismatch. Give arbitrarily large tables with one constant or rule out unbounded constructions for each constant. The result measures the cost of relaxing local equations. Exact iteration is still required to contradict boundedness of positive periodic points.

</details>

**如何着手**　先从 log₂3 的上侧有理逼近选定一个循环排列，再用连续等距相位和倒数总量定下整数表的高度。取整后须同时检查全表校正、各边绝对误差以及至少一处失配。交付需要任意大的表和一个共同常数，推翻须排除每个常数下的无界构造。这个检验能衡量局部方程放宽的后果，仍缺严格等式，不能用来反驳正周期点有界。

**纸面推导**

由于 $2^p\ne3^q$ 对正整数 $p,q$ 成立，$\alpha=\lg3$ 无理。先构造任意大的互素 $A,K$ 使 $0<d=A-K\alpha<1/K$。对 $\alpha$ 反复取整数部分 $a_j$ 和余部的倒数，令 $p_j=a_jp_{j-1}+p_{j-2}$、$q_j=a_jq_{j-1}+q_{j-2}$，初值 $(p_{-2},q_{-2})=(0,1)$、$(p_{-1},q_{-1})=(1,0)$。无理性保证过程不终止。相邻两列的行列式为 $(-1)^{j-1}$，各分数既约，分母在首两项以后严格增加。将下一完整商 $t>1$ 代回得 $\alpha=(tp_j+p_{j-1})/(tq_j+q_{j-1})$，故奇数 $j$ 给所需上逼近。取 $A=p_j,K=q_j$，充分大时 $K<A<2K$。

设 $c=(\sum_{i<K}2^{-i/K})/(3\ln2\,d)$ 和 $z_i=c2^{i/K}$。有 $c\asymp K/d$，相邻 $z_i$ 的间距至少 $c\ln2/K$，趋向无穷。先各取最近的正奇数。若所有指定的等式恰好成立，则把首项再加 2。由于 $A$ 非 $K$ 的倍数，首项的目标下标不是自身，故该行随即失配。所得 $x_i$ 仍严格递增，且 $|x_i-z_i|\le3$。

于是 $\lg x_i-\lg x_0-i/K=O(1/c)$。由 $0\le u-\ln(1+u)\le u^2/2$ 对 $u\ge0$ 成立，每个校正量与 $1/(3z_i\ln2)$ 相差 $O(1/c^2)$，后者之和恰为 $d$。总差为 $O(K/c^2)=O(d^2/K)$。令 $j=(i+A)\bmod K$、$b=\lfloor(i+A)/K\rfloor$，于是
$$2^b z_j=z_i2^{A/K}=3z_i2^{d/K}.$$
因 $b$ 仅为 1 或 2，取整带来的误差一致有界，而 $z_i(2^{d/K}-1)=O(cd/K)=O(1)$。把所有绝对常数并为一个 $C$ 即得。指定顺序是一条长为 $K$ 的循环排列，但至少一条规定的边不满足真迭代等式。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let L : ℕ → ℝ := fun x => Real.log (x : ℝ) / Real.log 2; let a : ℝ := Real.log 3 / Real.log 2; ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, ∃ A K : ℕ, N < K ∧ K < A ∧ A < 2 * K ∧ Nat.Coprime A K ∧ (let d := (A : ℝ) - (K : ℝ) * a; 0 < d ∧ d * (K : ℝ) < 1 ∧ ∃ x : ℕ → ℕ, (∀ i < K, 0 < x i ∧ x i % 2 = 1) ∧ (∀ i < K, ∀ j < K, i < j → x i < x j) ∧ (K : ℝ) ≤ C * d * (x 0 : ℝ) ∧ d * (x 0 : ℝ) ≤ C * (K : ℝ) ∧ (∀ i < K, |L (x i) - L (x 0) - (i : ℝ) / (K : ℝ)| * (K : ℝ) ≤ C * d) ∧ |(∑ i ∈ Finset.range K, (L (3 * x i + 1) - L (3 * x i))) - d| * (K : ℝ) ≤ C * d ^ 2 ∧ (let r : ℕ → ℕ := fun i => 2 ^ ((i + A) / K) * x ((i + A) % K); (∀ i < K, |3 * (x i : ℝ) + 1 - (r i : ℝ)| ≤ C) ∧ (∃ i < K, 3 * x i + 1 ≠ r i))))
~~~

</details>

## drift-sparse-peak

**少量缺失前驱时被迫出现的近共振峰**　数学推导　[L-collatz-drift-sparse-peak](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-drift-sparse-peak)

正整数上，T 将偶数减半，将奇数 x 变为 (3x+1)/2。令 U(x)=exp(2πi log₂x)，D(h)=|1−U(3)^h|。取任意有限正整数集 S，O 为其中的奇数，n=|O|，q 是 S 中没有任何来自 S 的 T 前驱的点数。证明存在绝对常数 c&gt;0 和自然数 N，使每当 n≥N 且 q⁴⁰≤n¹⁹，都有整数 1≤h≤2n 满足 nD(h)¹⁰⁰≤1 且 |∑\_{x∈O} U(x)^h|²≥c n ln n。允许 T(S) 超出 S。

<details><summary>English statement and starting points</summary>

On positive integers T halves even x and sends odd x to (3x+1)/2. Put U(x)=exp(2πi log₂x) and D(h)=|1−U(3)^h|. For any finite set S of positive integers let O be its odd members, n=|O| and q the number of members of S without a T predecessor in S. Prove that there are an absolute c&gt;0 and a natural N such that whenever n≥N and q⁴⁰≤n¹⁹ there is an integer 1≤h≤2n with nD(h)¹⁰⁰≤1 and |∑\_{x∈O} U(x)^h|²≥c n ln n. Images may leave S.

A nonnegative triangular kernel has a diagonal contribution on a finite set. Use the weighted displacement bound at the odd point count to remove frequencies away from resonance. Count the remainder by separating unequal integer powers. Supply uniform thresholds and constants or force the largest eligible squared amplitude divided by n ln n arbitrarily low at unbounded sizes. The test also applies to open paths, so observing a peak alone cannot certify closure.

</details>

**如何着手**　有限点集的非负三角核有一个可见的对角贡献。先在奇点数尺度上用带权位移界扣掉远离共振的部分，再从不同整数幂的间距估计余下频率个数。要给出统一门槛和比例常数，反驳必须在无界奇点数上让所有合格频率的最大平方振幅相对 n ln n 任意小。该结论也适用于开弧，检出这样的峰仍然不能据此认定整圈闭合。

**纸面推导**

取全体成员权重为 1。每个点的入边数是整数，故带权亏损恰为 $q$。令 $H=n$，带权相位估计给出
$$\sum_{h=1}^{2n}D(h)^2|P(h)|^2\ll n^{39/20}+nq^2\ll n^{39/20}.$$
取 $R=\{1\le h\le2n:nD(h)^{100}\le1\}$。在 $R$ 外的平方和至多 $O(n^{39/20+1/50})=o(n^2)$。另一方面，取 $L=2n+1$，$F_L(t)=L^{-1}|\sum_{0\le j<L}\exp(2\pi ijt)|^2$。对 $x,y\in O$ 的有序对求和 $F_L(\lg x-\lg y)$。核非负且对角和为 $Ln$，展开有限乘积得到
$$n^2+2\sum_{h=1}^{2n}(1-h/L)|P(h)|^2\ge Ln.$$
故 $n$ 充分大时，$R$ 内平方和至少 $n^2/4$。

说明频带的基数。若 $|U(3)^i-v|,|U(3)^j-v|\le\eta$ 且 $i<j$，三角不等式给 $D(j-i)\le2\eta$。记 $a=j-i$，$p$ 为最接近 $a\lg3$ 的整数。$3^a,2^p$ 为相异正整数，且较大者不超过 $2\cdot3^a$。所以
$$2\eta\ge D(a)\ge4|a\lg3-p|\ge2/(3^a\ln2).$$
于是连续 $M$ 个整数在这个半径 $\eta<1$ 的圆盘中至多有 $1+M\ln3/\ln(1/\eta)$ 次命中。取 $v=1$、$\eta=n^{-1/100}$、$M=2n$ 得 $|R|\ll n/\ln n$。频带中最大的平方振幅至少为常数倍 $n\ln n$。所有门槛与 $S$ 无关。

附用引理

以 $\mu=\sum_{x\in S}f(x)\delta_x$ 表示有限质量，集外权为零。记向前移动一步的质量为 $T_*\mu$，其在 $y$ 的权等于所有前驱权之和。两测度等质量，且 $\mu-T_*\mu$ 的正部总量为 $B$，故其绝对值总量为 $2B$。对测试函数 $U(x)^h$ 作差，偶步相位不变，得到
$$(1-U(3)^h)P(h)=\sum_{x\in O}f(x)(U(3x+1)^h-U(3x)^h)+e_h,\qquad |e_h|\le2B.$$
总误差在 $1\le h\le2H$ 上的欧氏范数至多 $2\sqrt{2H}B$。

在二倍区间 $Y=2^j\le x<2Y$ 内，由带权计数引理及 $f^2\le f$，
$$\sum f(x)^2\ll Y^{19/20}+(1+j)^2 B.$$
这里计数引理中的亏损记作 $D$，在本题对应 $B$。把同一段的相位差向量取欧氏范数，用相邻真数的分离估计得
$$\ll\sqrt{H+Y}\min(1,H/Y)\bigl(Y^{19/40}+(1+j)\sqrt B\bigr).$$
对 $Y\le H$ 的段求和，主项为 $O(H^{39/40})$，额外部分为 $O(\sqrt{HB}(1+\ln H)^2)$。对 $Y>H$，主项按 $H Y^{-1/40}$ 求和，额外部分按 $H(1+j)\sqrt{B/Y}$ 求和，两部分都不超过前面同阶界。三角不等式后平方，总上界为
$$O(H^{39/20}+HB(1+\ln H)^4+HB^2).$$
最后用 $2B(1+\ln H)^4\le B^2+(1+\ln H)^8$ 和 $(1+\ln H)^8\ll H^{19/20}$ 即得。若取若干输入互异的前向段，权取 1，则除每段首点以外的输入都有来自本集的前驱，故 $B$ 至多为段数。

正整数上，T 把偶数减半，把奇数 x 送到 (3x+1)/2。取任意有限正整数集 S，在 S 上给每点赋予区间 [0,1] 内的实权重 f。每个 y∈S 的亏损是 f(y) 减去 S 中所有满足 T(x)=y 的 x 的权重之和后与 0 取较大者。令 D 为这些亏损之和。证明存在统一的实数 r>1 和 C>0，满足 r²⁰<2¹⁹，且对每个整数 t≥0，S 中不超过 2ᵗ 的点的权重之和至多 Crᵗ+t(t+1)D/2。S 中的点无需周期性。

令 $\mu(E)=\sum_{x\in S\cap E} f(x)$，$E$ 为任意正整数子集。有限测度的总量在取整个空间的原像时不变，故
$$
\mu(T^{-1}E)-\mu(E)=\mu(E^c)-\mu(T^{-1}E^c)\le D.
$$
最后一步先对 $S\cap E^c$ 的每个靶点聚合所有入边并取正部。$E^c\setminus S$ 的入边只产生非正项。迭代得 $\mu(T^{-t}E)\le\mu(E)+tD$。

写 $w_t(x)$ 为前 $t$ 步的奇输入数。令 $z=12/7$。$1\le x\le 2^{t-1}$ 时，配对的 $x$ 和 $x+2^{t-1}$ 在前 $t-1$ 个输入上奇偶相同。在第 $i$ 次迭代后，两值之差为 $2^{t-1-i}3^{w_i(x)}$，适用至 $i=t-1$，故最后一个输入奇偶相反。逐对归纳得
$\sum_{1\le x\le 2^t}z^{w_t(x)}=(1+z)^t$，零步基值为 1。因 $3^{147}<2^{233}$，若 $2^t<4\cdot3^{w_t(x)}$，则 $3^{w_t(x)+2}>2^t\ge 3^{147t/233}$。这样的起点至多 $z^2 r^t\le4r^t$ 个，其中 $r=(1+z)z^{-147/233}$。整数比较
$$
7^{86}12^{147}<19^{233},\qquad
19^{4660}<2^{4427}(7^{86}12^{147})^{20}
$$
给出 $r>1$ 和 $r^{20}<2^{19}$。

令 $N_t=\mu([1,2^t])$。逐步乘 2 展开得 $2^t T^t x\le3^{w_t(x)}(x+2^t-1)$，因为第 $i$ 步若有加项，至多贡献 $2^i3^{w_t(x)}$。对 $t\ge1$，区间里除上述例外外都有 $T^t x\le 2^{t-1}$。每个例外权重至多 1，所以
$N_t\le N_{t-1}+tD+4r^t$。从 $N_0\le1$ 求和即可取 $C=1+4r/(r-1)$。

令 U(x)=exp(2πi log₂x)。证明存在绝对常数 C>0，使任意正整数 H,Y，任意由 Y≤x<2Y 内的整数组成的集合 S 和任意复数权 a_x 都满足 ∑_{h=1}^{2H}|∑_{x∈S} a_x(U(3x+1)^h−U(3x)^h)|²≤C(H+Y)min(1,H/Y)²∑_{x∈S}|a_x|²。对 S 无奇偶或迭代条件。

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
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let U : ℕ → ℂ := fun x => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((Real.log (x : ℝ) / Real.log 2 : ℝ) : ℂ)); let D : ℕ → ℝ := fun h => ‖1 - (U 3) ^ h‖; ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ S : Finset ℕ, (∀ x ∈ S, 0 < x) → (let O := S.filter (fun x => x % 2 = 1); let n := O.card; let q := (S \ S.image T).card; N ≤ n → q ^ 40 ≤ n ^ 19 → ∃ h : ℕ, 1 ≤ h ∧ h ≤ 2 * n ∧ (n : ℝ) * D h ^ 100 ≤ 1 ∧ c * (n : ℝ) * Real.log (n : ℝ) ≤ ‖∑ x ∈ O, U x ^ h‖ ^ 2))
~~~

</details>

## drift-reciprocal-transfer

**奇输入相位与偶输入倒数相位的统一误差**　数学推导　[L-collatz-drift-reciprocal-transfer](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-drift-reciprocal-transfer)

正整数上，T 将偶数减半，将奇数 x 变为 (3x+1)/2。记 U(x)=exp(2πi log₂x)。任取正整数 H,Y 和有限个相异正本原圈，每圈最小点至少为 Y。各圈 C 只计一周，令 P\_C 为奇输入上 U(x)^H 之和，R\_C 为偶输入上 U(x)^H/x 之和。写 w=U(3)^H，t=2πiH/ln2。证明存在统一 V&gt;0，使 ∑\_C|(1−w)P\_C|≤VH Y^(−1/20)，同时 ∑\_C|(3−2w)(1−w)P\_C−twR\_C|≤VH²Y^(−21/20)。

<details><summary>English statement and starting points</summary>

On positive integers T halves even x and sends odd x to (3x+1)/2. Put U(x)=exp(2πi log₂x). Take arbitrary positive integers H,Y and any finite family of distinct positive cycles with minima at least Y. For each cycle C, over one least period let P\_C sum U(x)^H on odd inputs and R\_C sum U(x)^H/x on even inputs. Write w=U(3)^H and t=2πiH/ln2. Prove that a uniform V&gt;0 gives both ∑\_C|(1−w)P\_C|≤VH Y^(−1/20) and ∑\_C|(3−2w)(1−w)P\_C−twR\_C|≤VH²Y^(−21/20).

Permute the phase functions based at x and x+1 along each cycle. Even inputs preserve the first, while odd inputs give a fixed factor for the second. Expand both differences and eliminate the reciprocal term on odd inputs, then bound the remainder by counting periodic points. Prove both estimates with absolute values inside the cycle sum or make a normalized error unbounded. A bound at each fixed frequency need not give the second order accuracy near resonance. Cancellation between cycles is unavailable.

</details>

**如何着手**　对整圈分别置换以 x 及 x+1 为自变量的相位函数，前者在偶步保持，后者在奇步精确乘上固定因子。展开两组差值后尝试消去奇输入的倒数项，再用正周期点的计数控制余量。须给出逐圈取模的两条统一界，否定须使至少一项的归一化误差无界。只得固定频率的有界性不足以看出近共振处的二阶精度，也不能在多个圈相加后才取绝对值。

**纸面推导**

每个圈上取 $O,E$ 为奇偶输入集。令 $\tau=2\pi H/\ln2$、$t=i\tau$、$w=U(3)^H$，$Q=\sum_{x\in O}U(x)^H/x$。先把测试函数 $U(x)^H$ 沿圈置换，偶输入处不变，得到
$$(1-w)P=\sum_{x\in O}(U(3x+1)^H-U(3x)^H).$$
故左边模至多 $\tau\sum_{x\in O}(3x)^{-1}$。同时对 $u\ge0$，
$$|\exp(t\ln(1+u))-1-tu|\le(\tau^2+\tau)u^2/2,$$
这是把 $|\exp(iv)-1-iv|\le v^2/2$ 与 $0\le u-\ln(1+u)\le u^2/2$ 相加所得。于是记 $E_2=\sum_{x\in C}x^{-2}$，有
$$3(1-w)P=t w Q+O(H^2 E_2).$$

再用测试函数 $U(x+1)^H$。奇步有 $2(Tx+1)=3(x+1)$，偶步有 $2(Tx+1)=x+2$，故
$$(1-w)\sum_{x\in O}U(x+1)^H=\sum_{x\in E}(U(x+2)^H-U(x+1)^H).$$
在左右分别按 $u=1/x$ 和 $u=2/x$ 用同一展开，得到
$$(1-w)(P+tQ)=tR+O(H^2 E_2).$$
乘以 $w$，用第一式消去 $twQ$，左侧的主项变为 $[w+3(1-w)](1-w)P=(3-2w)(1-w)P$。全程未除以可能很小的 $1-w$。

不同圈不相交，每个点至少为 $Y$。由正周期点的严格计数指数，$\sum x^{-19/20}$ 对所有正周期点收敛。故 $\sum_C\sum_{x\in C}x^{-1}\ll Y^{-1/20}$，$\sum_C E_2\ll Y^{-21/20}$，逐圈取绝对值后相加即得。对于固定 $H$，$w\ne1$，第一界也给各圈 $P$ 绝对和的收敛。

附用引理

以下写 $\alpha=\log_2 3$，$s=19/20$。先证明一个会反复用到的已知估计。正周期点中不超过 $2^t$ 的个数 $p_t$ 满足 $p_t\le c r^t$，其中 $1<r<2^s$。

设 $w_t(x)$ 计前 $t$ 步的奇输入，$\lambda=12/7$。对 $1\le x\le2^t$，从 $x$ 与 $x+2^t$ 出发，在第 $i\le t$ 步的差为 $2^{t-i}3^{w_i(x)}$。在 $i<t$ 时差为偶数，两者走同一分支，从而归纳成立。第 $t$ 步差为奇数，接下来的输入奇偶相反，故
$$\sum_{x=1}^{2^t}\lambda^{w_t(x)}=(1+\lambda)^t.$$
由 $3^{147}<2^{233}$，若 $2^t<4\cdot3^{w_t(x)}$，则 $w_t(x)+2>147t/233$。这种输入至多 $\lambda^2 r^t\le4r^t$ 个，其中 $r=(1+\lambda)\lambda^{-147/233}$，显然 $r>1$，而 $r^{20}<2^{19}$ 等价于可直接乘方核实的整数不等式 $19^{4660}<2^{4427}7^{1720}12^{2940}$。

对其余输入，逐步展开 $2^tT^t x$，每个奇步的加一项至多贡献 $2^i3^{w_t(x)}$，故
$$2^tT^t x\le3^{w_t(x)}(x+2^t-1)\le 2^t\cdot 2^{t-1}\quad(t\ge1).$$
$T^t$ 在正周期点上单射，因为碰撞后可再迭代至两个周期的公倍数。于是 $p_t\le p_{t-1}+4r^t$，从 $p_0\le1$ 得所称估计。特别地，每个 $Y=2^j$ 上，$[Y,2Y)$ 内正周期点至多 $c'Y^s$ 个。由于 $r<2^s$ 严格，按这些区间求和还得 $\sum_{x\ {\rm 正周期点}} x^{-s}<\infty$。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => X i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; let C : ℕ → ℕ → Prop := fun x A => 0 < x ∧ 0 < A ∧ X A x = x ∧ ∀ j : ℕ, 0 < j → j < A → X j x ≠ x; let a : ℝ := Real.log 3 / Real.log 2; let D : ℕ → ℕ → ℝ := fun A x => (A : ℝ) - a * (W A x : ℝ); let Btm : ℕ → ℕ → Prop := fun x A => C x A ∧ ∀ i < A, x ≤ X i x; let Cy : ℕ × ℕ → Prop := fun z => Btm z.1 z.2; let K : ℕ × ℕ → ℕ := fun z => W z.2 z.1; let d : ℕ × ℕ → ℝ := fun z => D z.2 z.1; let g : ℕ × ℕ → ℕ := fun z => Nat.gcd z.2 (K z); let den : ℕ × ℕ → ℕ := fun z => K z / g z; let num : ℕ × ℕ → ℕ := fun z => z.2 / g z; let U : ℕ → ℂ := fun x => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((Real.log (x : ℝ) / Real.log 2 : ℝ) : ℂ)); let P : ℕ × ℕ → ℕ → ℂ := fun z h => ∑ i ∈ O z.2 z.1, U (X i z.1) ^ h; let R : ℕ × ℕ → ℕ → ℂ := fun z h => ∑ i ∈ (Finset.range z.2).filter (fun i => X i z.1 % 2 = 0), (U (X i z.1) ^ h) / (X i z.1 : ℂ); ∃ V : ℝ, 0 < V ∧ ∀ H Y : ℕ, 0 < H → 0 < Y → ∀ S : Finset (ℕ × ℕ), (∀ z ∈ S, Cy z ∧ Y ≤ z.1) → (let w : ℂ := U 3 ^ H; let t : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (H : ℂ) / (Real.log 2 : ℂ); (∑ z ∈ S, ‖(1 - w) * P z H‖) ≤ V * (H : ℝ) * (Y : ℝ) ^ (-(1 / 20 : ℝ)) ∧ (∑ z ∈ S, ‖(3 - 2 * w) * (1 - w) * P z H - t * w * R z H‖) ≤ V * (H : ℝ) ^ 2 * (Y : ℝ) ^ (-(21 / 20 : ℝ))))
~~~

</details>

## drift-narrow

**真实本原圈的约分分母与漂移能否同时过小**　开放问题 · 真值未定　[L-collatz-drift-narrow](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-drift-narrow)

开放问题，真值未知。正整数上，T 将偶数减半，将奇数 x 变为 (3x+1)/2。任取正本原圈，A 为最短正返回时间，K 为这 A 步的奇输入数，Δ=A−K log₂3，k=K/gcd(A,K)。是否存在与圈无关的实常数 c&gt;0，使每一个正整数本原圈都满足 kΔ≥c？允许从圈上任一点开始计数。否定须给出真实本原圈使 kΔ 任意接近零，不能把圈长和奇步数当成任意一对正整数。

<details><summary>English statement and starting points</summary>

Open problem, truth unknown. On positive integers T halves even x and sends odd x to (3x+1)/2. Consider a positive cycle of least period A. Write K for its odd input count over one lap, Δ=A−K log₂3 and k=K/gcd(A,K). Is there a real constant c&gt;0 independent of the cycle such that kΔ≥c for every positive integer cycle counted over its least period? Any starting phase is allowed. Refutation requires genuine cycles with kΔ arbitrarily close to zero. Arbitrary pairs of positive integers do not suffice.

This is open and its truth is unknown. Group by the common divisor of A and K and compare determinants of distinct reduced directions. The dangerous denominators are sparse. Test the near alignment forced at the denominator frequency against actual odd inputs. A fixed direction has a positive lower bound, while uniformity across directions remains unresolved. Refutation requires genuine cycles with kΔ tending to zero, which would disprove boundedness of positive periodic points. A uniform proof would settle only this local question.

</details>

**如何着手**　开放，真值未知。先按 A 与 K 的最大公因数分组，在既约方向上比较两两行列式，可见最危险的分母分布稀疏。再试用分母频率上相位和的下界检验真实奇输入能否接近完全同相。固定一个方向已有正下界，仍缺跨方向的一致常数。反驳须给出 kΔ 趋零的真实本原圈列，这将否定正周期点有界。证明统一下界则只解决这个局部问题。

**已知切入点与缺口**

开放，真值未知。对每个真实本原圈有 $\Delta>0$。若 $F_3$ 成立，则只有有限多个本原圈，所有 $k\Delta$ 的最小值为正。反例必须给真实圈列使 $k\Delta\to0$，这会否定 $F_3$。只证本命题仍允许不同大分母方向有正的乘积下界，未给出圈数的上界。

写 $g=\gcd(A,K)$，$a=A/g$，$d=a-k\alpha=\Delta/g$。固定 $0<\theta<1$。在 $kd\ge\theta$ 的圈上，$g/k\le\Delta/\theta$。对最小点至少为 $Y\ge1$ 的这部分圈，由 $\Delta\le(3\ln2)^{-1}\sum_{x\ {\rm 奇输入}}x^{-1}$ 及正周期点的收敛倒数幂和，得 $\sum g/k\ll Y^{-1/20}/\theta$。

在 $kd<\theta$ 的其余方向中，若两既约方向不同且 $k_1\le k_2$，则
$$1\le |a_1 k_2-a_2 k_1|=|d_1 k_2-d_2 k_1|<\theta k_2/k_1.$$
所以不同方向的分母相差超过 $1/\theta$ 倍。这只限制方向的密集程度。固定一个方向时 $k\Delta\ge kd>0$，无限多不同方向仍需处理。同一方向的不同倍数须保留真实的 $g$。

平凡圈给 $k\Delta=2-\lg3$。若有反例列，取 $h=k$ 代入倍频锁定界可知奇输入的归一化相位和模趋于 1。可以尝试排除此种真实锁定。整数近似表允许有界边误差，且连分数上侧近似只处理 $kd$ 的算术大小，两者均未给出真实本原圈列。

附用引理

正圈不可能全为偶步，故 $K>0$。按时间次序列奇输入 $y_0,\ldots,y_{K-1}$。令 $c_j=\lg(1+1/(3y_j))$，$C_j=\sum_{t<j}c_t$。逐步取对数并忽略整数得
$$\lg y_j\equiv\lg y_0+j\alpha+C_j=\lg y_0+jA/K+e_j\pmod1,\qquad e_j=C_j-j\Delta/K.$$
全圈倍率乘积给 $C_K=\Delta>0$，所以若 $i<j$，$C_j-C_i$ 与 $(j-i)\Delta/K$ 均在 $[0,\Delta]$ 内，故 $|e_i-e_j|\le\Delta$。取所有 $e_j$ 的最大值与最小值的中点 $b$，则 $|e_j-b|\le\Delta/2$。

除去公共相位 $\exp(2\pi i h(\lg y_0+b))$ 后，第 $j$ 项为 $\exp(2\pi i h j A/K)$ 乘一个辐角绝对值至多 $\pi h\Delta$ 的因子。若 $k\mid h$，前一项恒为 1，且在 $h\Delta\le1/2$ 下实部都至少是 $\cos(\pi h\Delta)$。若 $k\nmid h$，前一列是公比不为 1 的完整几何和，和为零。因子与 1 的距离至多 $\pi h\Delta$，逐项求和得到另一侧。$K=1$ 时没有非倍频分支。

以下写 $\alpha=\log_2 3$，$s=19/20$。先证明一个会反复用到的已知估计。正周期点中不超过 $2^t$ 的个数 $p_t$ 满足 $p_t\le c r^t$，其中 $1<r<2^s$。

设 $w_t(x)$ 计前 $t$ 步的奇输入，$\lambda=12/7$。对 $1\le x\le2^t$，从 $x$ 与 $x+2^t$ 出发，在第 $i\le t$ 步的差为 $2^{t-i}3^{w_i(x)}$。在 $i<t$ 时差为偶数，两者走同一分支，从而归纳成立。第 $t$ 步差为奇数，接下来的输入奇偶相反，故
$$\sum_{x=1}^{2^t}\lambda^{w_t(x)}=(1+\lambda)^t.$$
由 $3^{147}<2^{233}$，若 $2^t<4\cdot3^{w_t(x)}$，则 $w_t(x)+2>147t/233$。这种输入至多 $\lambda^2 r^t\le4r^t$ 个，其中 $r=(1+\lambda)\lambda^{-147/233}$，显然 $r>1$，而 $r^{20}<2^{19}$ 等价于可直接乘方核实的整数不等式 $19^{4660}<2^{4427}7^{1720}12^{2940}$。

对其余输入，逐步展开 $2^tT^t x$，每个奇步的加一项至多贡献 $2^i3^{w_t(x)}$，故
$$2^tT^t x\le3^{w_t(x)}(x+2^t-1)\le 2^t\cdot 2^{t-1}\quad(t\ge1).$$
$T^t$ 在正周期点上单射，因为碰撞后可再迭代至两个周期的公倍数。于是 $p_t\le p_{t-1}+4r^t$，从 $p_0\le1$ 得所称估计。特别地，每个 $Y=2^j$ 上，$[Y,2Y)$ 内正周期点至多 $c'Y^s$ 个。由于 $r<2^s$ 严格，按这些区间求和还得 $\sum_{x\ {\rm 正周期点}} x^{-s}<\infty$。

**与开弧峰高的条件联系。** 设本题的界 $k\Delta\ge c>0$ 成立。由 $\Delta\le K/(3m\ln2)$，全圈最低点满足 $m\le K^2/(3cg\ln2)$，其中 $g=\gcd(A,K)$。按 [两个最低点](peak.md#peak-two-lows) 切开非平凡圈，若再有 [peak-endpoint-power](peak_plus.md#peak-endpoint-power) 中对两条弧都适用的统一界 $P\le C m^d$，则全圈峰高至多为 $C(K^2/(3c\ln2))^d$。还需排除这一固定幂范围内的无穷多圈，才可推出 $F_3$。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => X i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; let C : ℕ → ℕ → Prop := fun x A => 0 < x ∧ 0 < A ∧ X A x = x ∧ ∀ j : ℕ, 0 < j → j < A → X j x ≠ x; let a : ℝ := Real.log 3 / Real.log 2; let D : ℕ → ℕ → ℝ := fun A x => (A : ℝ) - a * (W A x : ℝ); ∃ c : ℝ, 0 < c ∧ ∀ x A : ℕ, C x A → c ≤ ((W A x / Nat.gcd A (W A x) : ℕ) : ℝ) * D A x)
~~~

</details>
