# 区间像对与单轨道的加权访问

先看两个同终点的起点。在窗口 $[0,8)$ 内，$4\to2\to1\to2$ 与 $5\to8\to4\to2$ 都在第 3 步到达 2，前 3 个输入都恰有 1 个奇数。两个起点只贡献 **1 个末像对**，但沿途最小倍率分别为 $1/4$ 与 $3/8$。若按最低倍率筛选至 $1/3$，必须保留 5 才能代表这一对。如何在合并后继续计数，决定了我们能把单条轨道的访问次数压到什么量级。

## 入口与结论范围

设 $T(x)=x/2$（偶）或 $(3x+1)/2$（奇），$J_j(x)$ 数 $x,Tx,\ldots,T^{j-1}x$ 中的奇数。以下用 $\lg=\log_2$，整数窗口 $I=[b,b+2^n)$ 可任意平移，$b,n,t\ge0$。记

$$
P_t(x)=(T^tx,J_t(x)),\quad N_t(I)=|P_t(I)|,\qquad
d_j(x)=3^{J_j(x)}2^{-j},\quad \mu_A(x)=\min_{0\le j\le A}d_j(x).
$$

| 目标 | 所需输入 | 读法 |
|---|---|---|
| $N_t(I)$ 在 $t\ge kn$ 的统一曲线 | 无额外矩假设 | 第 1 节，$k$ 可随 $n$ 增长 |
| 轨道在任意中心的临界加权和 | 无额外矩假设 | 第 2 节，幂指数约 $.94995553$ |
| $N_t(I)$ 在 $7.51n,20n,45n$ 的三档改进 | 前两档用短窗全输入矩，最后一档另用长窗代表矩 | 第 3 至 4 节，**均属条件推论** |
| 原指数 $.9316198$ 的轨道加权和 | 只用长窗代表矩 | 第 5 至 6 节，代表矩的解析证明仍待补齐 |

有经验的解题者可以直接选统一曲线、无条件加权和、带权递推或混合时钟，各自的题面自足。偏好有限组合可先处理奇重分层、首次越下、代表选取或三次起读的有理数证明。

相关背景是 Esm 的 [C01 关于无碰撞集合与访问的预印本](https://github.com/Esythium/math/blob/c0786207f4662c93118959e07a705c2d12beb76a/preprints/C01/collatz_preprint.tex) 和 [C02 的同时同重合并定义](https://github.com/Esythium/math/blob/c0786207f4662c93118959e07a705c2d12beb76a/preprints/C02/manuscript.tex#L36-L66)。[C01 的计数代码](https://github.com/Esythium/collatz-endpoint-lean/blob/d324b48484ce88a3d28863177855c09acd661b55/CollatzEndpoint/Counting.lean) 可供核对单层容量。下文给出多次重启、有限时间及代表权转移的推导，引用仅说明可复用的起点。题面目标仍须形式化证明，不能据此把两个外加矩估计列为已证。

**与已有区间界的关系。** [Lyapunov Weaver 的 rStation 预印本第 28 号 v3，第 1 节](https://rstation.ai/problems/collatz/papers/28)用 $G_h(m)$ 计任意平移区间的最大像对数。取 $m=2^n$，其定理 1 式 (2) 给出 $G_{n^2}(2^n)\le 2^{86}2^{\rho n}/(1+n)^{3/2}$。定理 A 另给非有效的幂次节省。仅用前一界和第 2 节的分圈删尾法，就能把该节的可和范围扩大到 $u>-1/2$。这里保留对所有轮数 $k$、所有 $t\ge kn$ 同时有效的初等递推，展示如何从逐层容量自足地推出加权访问界。文献比较只针对纸面陈述，本站仍需独立形式化。

## 1　按前缀奇重重启，常数不随层数增长

**有限层和。** `L-collatz-image-layer-restart` 把前 $n$ 步接到任意余程 $r$。同奇偶字意味着输入模 $2^n$ 同余，可从末步倒推，在奇分支约去与二幂互素的 3。因此每层 $J_n=s$ 至多有 $\binom ns$ 个输入。再算另一种容量。把 $I$ 切成至多 2 个商 $u=\lfloor x/2^n\rfloor$ 固定的部分。写 $x=u2^n+v$，$0\le v<2^n$。前 $n$ 步奇偶字与 $v$ 相同，第 $n$ 步两值相差 $u3^s$。从 $v$ 逐步归纳 $T^iv<2^{n-i}3^{J_i(v)}$，奇支用整数性给出至少 1 的间隙。于是该块第 $n$ 步像落在 $[u3^s,(u+1)3^s)$。若 $H(s)$ 控制任意 $2^{m_s}$ 窗口的余程像数，$m_s=\lceil s\lg3\rceil$，就有

$$
N_{n+r}(I)\le \sum_{s=0}^n\min\{\tbinom ns,2H(s)\}.
$$

原因是 $P_{n+r}(x)$ 由 $P_r(T^n x)$ 在第二坐标加回固定 $s$ 得到。$s=0$ 的补长取 1。

**带倾斜参数的单层界。** `L-collatz-image-tilted-atom` 取

$$
p=\log_3 2,\quad \rho=H_2(p),\quad a=\log_3\frac p{1-p},
\qquad
\binom ns\le B\,2^{\rho n+a(n-s/p)}/\sqrt{n+1}.
$$

$H_2$ 为二元熵，以 2 为底。由 $3^3<2^5$、$3^2>2^3$ 知 $3/5<p<2/3$。熵凹性与严格极大值给 $1/2<\rho<1$。先给二项式乘 $p^s(1-p)^{n-s}$。相邻项比值为 $(n-s)p/((s+1)(1-p))$，峰可取 $\lfloor(n+1)p\rfloor$。充分大 $n$ 时峰位比例 $v$ 位于固定内区间。Stirling 只需用于此峰，留下 $O(1/\sqrt n)$ 和指数
$n[H_2(v)+v\lg p+(1-v)\lg(1-p)]\le0$，后者用熵在 $p$ 处的切线。解开倾斜权即得上式，包括边缘层。有限小 $n$ 增大 $B$。

**收缩估计。** `L-collatz-image-entropy-contraction` 令

$$
g(q)=\frac{1-q}{2(1-\rho)},\quad
U(q,n)=\frac{2^{qn}}{(n+1)^{g(q)}},\quad
s_*=\frac{\rho+a}{q+a},\quad q'=qs_*,\qquad \rho\le q\le1.
$$

在上面的层和中用 $H(s)=C\,U(q,m_s)$。以实数
$$
h=s_*n-\frac{1/2-g(q)}{q+a}\lg(n+1)-D
$$
分开 $s/p\le h$ 和 $s/p>h$。$D>0$ 稍后固定。低层的 $m_s$ 严格递增，且
$U(q,m-1)/U(q,m)\le2^{1/2-\rho}<1$。因 $s_*$ 有统一正下界，充分大 $n$ 时 $h\ge c_0 n$，其中 $c_0>0$ 可取与 $D,q$ 无关的值，起算的 $n$ 可依赖 $D$。低层和至多为常数倍
$C2^{qh}(n+1)^{-g(q)}$，向上取整最多另费 2 倍。高层以倾斜单层界求几何和，相邻比至多 $2^{-a/p}$，得常数倍 $2^{\rho n+a(n-h)}(n+1)^{-1/2}$。关键恒等式为

$$
q'=\rho+a(1-s_*),\qquad
g(q')=g(q)+\frac{q(1/2-g(q))}{q+a}
=\frac12-\frac{a(1/2-g(q))}{q+a}.
$$

两项除以 $U(q',n)$ 后分别至多 $B_1C2^{-\rho D}$、$B_2 2^{aD}$，$B_1,B_2$ 为固定常数。先选 $D$ 让第一项至多 $C/2$，再定 $C$ 让第二项至多 $C/2$。小 $n$ 用层和至多 $2^n$，以及 $U(q',n)\ge1$。继续放大 $C$ 仍然可用，因为每项 $\min(b,\lambda v)\le\lambda\min(b,v)$ 对 $\lambda\ge1$ 成立。

**统一曲线。** `L-collatz-image-uniform-curve` 以 $Q_0=1$、$Q_{k+1}=Q_k(\rho+a)/(Q_k+a)$ 递推。对 $k$ 归纳证明
$$
t\ge kn\quad\Longrightarrow\quad N_t(I)\le C\,U(Q_k,n).
$$
从 $k$ 到 $k+1$，若 $m_s\le n$，则余程 $t-n\ge k m_s$。若 $m_s>n$，则 $s/p>n$，单层界给 $\binom ns\le B U(\rho,n)\le B U(Q_k,m_s)$。选 $2C\ge B$ 后，收缩式中该层的最小值就是二项式，可直接用输入数，无需假设能在更宽的窗口重启。形式化时若要使用对所有 $s$ 都有前提的有限层和，可在此分支先给 $H(s)=2^{m_s}$ 的平凡上界，再比较两式的最小项。

验算 $Q_1\approx.96636971$，$Q_2\approx.95546373$，$Q_7\approx.94998019$。首层用的是固定切线，首层数值本身没有改进 C01。多层的收益来自
$0\le Q_{k+1}-\rho\le[a/(\rho+a)](Q_k-\rho)$，并且每层都保留同一个 $C$。

## 2　一个不需要新矩输入的逃逸限制

`L-collatz-image-critical-potential` 取任意互异前缀 $x_i=T^ix$，$0\le i<L$，中心 $z\in\mathbb N$，$y_i=1+|x_i-z|$。证明对 $u>1/2$ 有
$$
\sum_{i<L}\frac1{y_i^\rho(1+\ln y_i)^u}\le C_u.
$$
将 $2^j\le y_i<2^{j+1}$ 的一圈装入长度 $2^m$ 的非负窗口，$m=j+2$ 即可，左端若越界便从 0 开始。忽略最后至多 $m^2$ 个时刻，其余候选时刻同时移后 $m^2$ 仍在互异段内，故相应的像对也互异。取统一曲线的 $k=m$。记 $\varepsilon_m=Q_m-\rho$，则 $m\varepsilon_m$ 与 $\varepsilon_m\lg(m+1)$ 均有界。因此
$$
U(Q_m,m)\ll2^{\rho m}/\sqrt{m+1}.
$$
乘每圈的最大权后，主项可用 $\sum_j(j+1)^{-u-1/2}$，删去项可用 $\sum_j(j+2)^2 2^{-\rho j}$。上界独立于 $x,z,L$。对无限不重复轨道得到同一正项级数收敛。若能对某个起点和固定中心证明它发散，该起点就必然重复。

## 3　代表、首次越下与实际下降

`L-collatz-image-fiber-maxima` 在每个非空 $P_t$ 原像中选一个使 $\mu_A$ 最大的点。任何阈值 $z$ 下，先按 $\mu_A\ge z$ 筛选，再取像，选出的集合与全体给出同一 $P_t$ 像。由 $J_{t+r}(x)=J_t(x)+J_r(T^tx)$，所有后续日期的像集也相同。文首 $4,5$ 的例子说明随意选点可能破坏这一性质。普通无权计数则可任取一个。

`L-collatz-image-first-drop` 用精确展开
$$
\frac{T^jx}{d_j(x)}=x+
\sum_{\substack{i<j\\ T^ix\ {\rm odd}}}\frac1{3d_i(x)}.
$$
若 $0<z\le1$，$j$ 是首次 $d_j<z$ 的日期，末步必为偶支，故 $z/2\le d_j<z$。同日不同奇重的倍率比至少为 3，所以同日首越者的 $J_j$ 唯一。乘回末倍率给
$d_jx\le T^jx\le d_jx+j/3$。例如 $x=5,z=1/2$，倍率依次为 $1,3/2,3/4,3/8$，在第 3 天首越，终值 $2$ 落在 $[15/8,23/8]$。

`L-collatz-image-stopped-cover` 给出可复用的有限式。设 $A\le t$，$0<z\le1$，$a>0$，$H\ge0$，所有 $P_t$ 单射的 $X\subseteq I$ 满足 $\sum_X\mu_A^a\le W$。若 $z2^n+A/3+1\le2^m$，且 $1\le j\le A$ 时任意 $m$ 位窗口的 $N_{t-j}$ 至多 $H$，则
$$
N_t(I)\le Wz^{-a}+AH.
$$
给每个末像对选一个代表。高于或等于阈值的代表由第一项控制。其余按首越日分组，每组在该日的像落入从 $\lfloor d_j b\rfloor$ 起的 $2^m$ 个连续整数。加回共同 $J_j$ 后每组的像对数至多 $H$。这里至多有 $A$ 组，无需再乘一次奇重范围。

`L-collatz-image-actual-minima` 单独处理全体正起点。令 $A=\lceil1.51n\rceil$，$\nu=\min_{n\le j\le A}d_j$，$v(x)=\min_{0\le j\le A}T^jx$。选取使 $d_j=\mu_A$ 的全程最低日，展开式仍给 $v(x)\le\mu_A x+A/3$。由 $607^{250}<393^{250}3^{99}$ 知 $0<c=\log_3(607/393)<.396$，故 $\mu_A^{.396}\le \nu^c$。对 $x>0$ 用小于 1 的幂次可加上界，
$$
\sum_{x\in I,\ x>0}(v(x)/x)^{.396}
\le\sum_{x\in I}\nu(x)^c+
O((n+1)^{.396}2^{.604n}).
$$
余项由最初 $2^n$ 个正整数的 $x^{-.396}$ 之和控制。给定 $\lambda>0$，若要计始终 $T^jx\ge\lambda x$ 的正起点数，右边乘 $\lambda^{-.396}$ 即可。只知道某组代表的权和，无法在这里代入全体输入。

## 4　把两种矩假设接到不同时间

**统一的带权递推。** `L-collatz-image-weighted-iteration` 设 $A(n)\le Ln+1$，$a>0$，$0<\theta<1$。使用下列**外加条件**，常数对所有 $n,b,X$ 一致，
$$
R(A,a,\theta):\qquad
\sum_{x\in X}\mu_{A(n)}(x)^a\le B2^{\theta n}
\quad\text{当 }X\subseteq I,\ P_{A(n)}|_X\text{ 单射}.
$$
若 $t\ge A(n)$，$P_t$ 单射会推出同一集合上 $P_{A(n)}$ 单射，所以可用此条件控制末像代表。给定 $\theta\le Q_0\le1$、$E_0\ge0$，令
$$
s=\frac{\theta+a}{Q_k+a},\quad
Q_{k+1}=sQ_k,\quad E_{k+1}=L+sE_k,\quad
F(q,n)=(n+1)^{a/\theta}2^{qn}.
$$
假设 $t\ge E_0n$ 时 $N_t(I)\ll F(Q_0,n)$。则存在与 $k$ 无关的 $C$，使 $t\ge E_kn+k$ 时 $N_t(I)\le C F(Q_k,n)$。平凡起点可取 $(Q_0,E_0)=(1,0)$。

从 $k$ 推到 $k+1$，取
$$
m=\left\lfloor sn-\frac{\lg(n+1)}{\theta}-D\right\rfloor,\qquad
z=2^{m-1-n}.
$$
因 $s\ge(\theta+a)/(1+a)>0$，充分大 $n$ 时有 $1\le m\le n$ 且 $A(n)/3+1\le 2^{m-1}$。对任一首越日 $j\le A(n)$，有 $t-j\ge E_km+k$。套用有限式，高权代表贡献至多
$$
B\,2^{\theta n+a(n+1-m)}
\le B2^{a(D+2)}F(Q_{k+1},n),
$$
因为 $Q_{k+1}=\theta+a(1-s)$。低权代表按日合计的上界除以 $C F(Q_{k+1},n)$ 后至多
$$
(Ln+1)(n+1)^{-Q_k/\theta}2^{-Q_kD}\le(L+1)2^{-\theta D}.
$$
先取 $D$ 让它至多 $1/2$，再选 $C$ 覆盖高权项、起始估计和有限小规模。这样归纳中不需要逐层消耗指数余量。

**数值档位。** `L-collatz-image-mixed-clocks` 使用两项尚待证明的输入。

1. 短窗 $A(n)=\lceil1.51n\rceil$，$\nu,c$ 同第 3 节。假设 $\sum_{x\in I}\nu(x)^c\ll2^{.93165598n}$。选任何子集并用 $\mu_A^{.396}\le\nu^c$，可得 $R(A,.396,.93165598)$。
2. 长窗 $A(n)=5n$，只假设 $R(A,.396,.9316198)$。可从更强的代表权 $\mu_A^c$ 推出，因为 $\mu_A\le1$。这条假设允许每个末像对至多取一名代表，给出的是加权总和。**不能由此把 $5n$ 当成最后一档像数的时长。**

用 $a=.396$ 和上述递推，全部小数作为精确分数，得到下表的严格上界。

| 读长系数 $L$ | 起点 $(Q_0,E_0)$ | 层数 $k$ | $Q_k$ 小于 | $E_k$ 小于 | 可用的 $(t/n,\text{幂指数})$ |
|---:|---:|---:|---:|---:|---:|
| 1.51 | $(1,0)$ | 5 | .93180632 | 7.50745 | $(7.51,.931807)$ |
| 1.51 | $(1,0)$ | 13 | .93165599 | 19.58614 | $(20,.931656)$ |
| 5 | $(.931656,20)$ | 5 | .931619886 | 44.99915 | $(45,.93162)$ |
| 5 | $(1,0)$ | 11 | .93161991 | 54.85468 | $(55,.93162)$，只需长窗 |

每行时间余量最终覆盖加上的 $k$ 步，指数余量吸收 $(n+1)^{a/\theta}$。小规模直接用 $2^n$ 增大常数。表的前 3 行构成混合时钟题，末行给出一条不要求短窗全体矩的备选路线。用下列 Python 片段可重算第 3 行，改动起点、读长和层数即可检查其他行。

~~~python
from fractions import Fraction as F
q, E = F(".931656"), F(20)
theta, a = F(".9316198"), F(".396")
for _ in range(5):
    s = (theta+a)/(q+a)
    q, E = s*q, 5+s*E
assert q < F(".931619886") and E < F("44.99915")
~~~

## 5　三次起读能单独验证到哪一步

`L-collatz-image-three-reads` 是关于实数的有限命题。可把 $M$ 理解为最低倍率的下降位数除以 $n$，$\delta$ 为相对于基准价格的缺口。为方便复核，这里完整写出条件 $K(\delta,M)$。取非负数列 $r,z,G,f,\ell$，$r_0=z_0=M,G_0=0$。令
$$
W_i=1-M+r_i,\quad U_0=\delta,\qquad
U_i=\delta-1.32M+1.417r_i+.268z_i-.0019696G_i\quad(i>0).
$$
要求 $U_2\ge0$。对 $i=0,1$，下标 $+$ 表示下一项，无下标表示当前项。要求
$$
(W-G-f)/8\le G_+\le\ell+.128W,\qquad
U\ge .0014 f+.000490\ell+.138r_++ .04135z_+ .
$$
当 $G_+\le.21$、$.375W-r/2-\ell>.26$、$z+.022W+.585f<.10$ 同时成立时，把 $.138$ 换成 $.2464$ 的加强式也必须成立。

假设 $0\le M\le.05$ 且 $\delta\le.00003620$。从粗式得 $f_0<.026,\ell_0<.074$，故 $G_1<.202$，其余两个触发量分别大于 $.375-.025-.074=.276$ 和小于 $.05+.022+.585\cdot.026<.088$。首个加强式给 $r_1<.00015,z_1<.00088$。由于 $1.417/.2464$ 与 $.268/.04135$ 均小于 $6.5$，
$$
0\le U_1\le 7.5\delta-1.32M-
.0019696(1-\delta/.0014)/8 < .000032-1.32M.
$$
于是 $M<.000025$，$f_1<.023,\ell_1<.066$，$.999975<W_1<1.001$。代入得 $G_2<.195$，另两个触发量分别大于 $.30$ 与小于 $.04$。第二个加强式也可用。

以 $1,\gamma,\gamma^2$ 加权两条加强式与 $U_2\ge0$，$\gamma=.153$。因 $1.417\gamma<.2464$、$.268\gamma<.04135$，消去端点得
$$
(1+\gamma+\gamma^2)\delta\ge .0014(f_0+\gamma f_1)
+1.32(\gamma+\gamma^2)M+.0019696(\gamma G_1+\gamma^2G_2).
$$
先代 $G_2\ge(1-M-G_1-f_1)/8$，再代 $G_1\ge(1-f_0)/8$。余下 $f_0,f_1,M$ 的系数均正。故
$$
\delta\ge\frac{.0019696(\gamma+7\gamma^2/8)}{8(1+\gamma+\gamma^2)}>.00003630,
$$
矛盾。只需用有理数核查严格不等式。

**由等权片到代表矩。** `L-collatz-image-slice-lift` 将上述有限命题应用于一条显式的附加假设。对所有充分大 $n$，每个非空、$P_{5n}$ 单射、$\mu_{5n}\equiv2^{-Mn}$ 且 $0\le M\le.05$ 的有限集合 $X\subseteq I$，要求
$$
K\big(.93165597+.396M-\lg|X|/n,M\big).
$$
这是针对每个浅层等权集的**精确有限证书假设**。仅从坏序列抽出子列，在归一化轮廓的极限上得到若干无误差不等式，尚不足以给出这个全称有限假设。用极限法时可另证反例序列必导致矛盾，或先建立含误差的有限版并核算误差，两种做法的量词不同。此处没有证明这些集合产生所需的局部矩、联合采样和重启约束。

在该假设下，按首次达到最低倍率的日期及奇重分浅层，最多 $(5n+1)^2$ 片。每个非空片由上题得到
$|X|2^{-.396Mn}<2^{.93161977n}$。深层 $\mu_{5n}<2^{-.05n}$ 按首次越下这个阈值的日期分组，组内奇重固定。因 $P_{5n}$ 单射，同组在该日的像必互异。每组人数至多 $2^{.95n}+5n/3+1$，每人权至多 $2^{-.0198n}$，主指数为 $.9302$。两边都有严格余量吸收多项式片数，得到 $R(5n,.396,.9316198)$，这里 $5n$ 简写为读长函数。

**与极限路径的衔接。** 如果能证明的只有坏序列上的极限约束，可以采用以下较弱的充分条件。假设每列 $n\to\infty$ 的非空浅层等权代表集，若 $\limsup\delta\le.00003617$，便有子列的 $(\delta,M)$ 收敛到某个满足 $K$ 的点。反设长窗代表矩失败，可取位数趋于无穷的一列，权和至少为 $2^{.9316198n}$。前述深层估计使浅层至少保留一半，故有一片权和不小于 $2^{.9316198n}/(2(5n+1)^2)$。这给 $\delta\le.00003617+\lg(2(5n+1)^2)/n$。沿假设提供的子列取极限，与三次起读的有限数值命题冲突。这个论证可以绕开精确有限证书，但其子列存在性依旧需要解析证明。使用时要明确自己证的是哪一种充分条件。

## 6　仅用代表矩的逃逸推论

`L-collatz-image-escape-series` 只要求长窗代表矩。取 $\theta=.9316198$，$a=.396$。从平凡起点递推 $k=n$ 层，$E_n\le5n$ 且
$Q_{k+1}-\theta\le[a/(\theta+a)](Q_k-\theta)$。故在 $5n^2+n$ 步后，每个 $n$ 位窗口的像对数至多为常数倍 $(n+1)^{a/\theta}2^{\theta n}$。第 2 节逐圈先删段尾的方法仍可用，每圈删至多 $5m^2+m$ 项。于是对 $u>1+a/\theta$ 有
$$
\sum_{i<L}\frac1{y_i^\theta(1+\ln y_i)^u}\le C_u
$$
统一适用于任意互异前缀、任意非负整数中心及起点。临界幂 $\theta$ 保留了原代表矩的指数，代价是对数因子。特别地，对每个 $\sigma>\theta$，由对数慢于任意正幂可知无限不重复轨道必满足 $\sum_i(1+T^ix)^{-\sigma}<\infty$。

若想由此排除一切逃逸，仍须为所有相关轨道证明足以产生发散的访问下界。仅凭稀疏上界不能完成这一步。即使排除逃逸，也还须独立处理非平凡周期。

## English summary

Count distinct pairs of a shortcut iterate and its cumulative odd count. The elementary restart argument has a constant uniform in the number of stages. Its limiting exponent is the binary entropy of $\log_3 2$, with a square-root logarithmic gain. This yields a uniform weighted sum around every integer center on any nonrepeating prefix.

The stronger numerical clocks are conditional. The short window assumes a moment over all starts. The long window assumes a moment only on sets with distinct terminal pairs. A finite three-read argument checks a numerical implication, while producing its exact hypotheses on all shallow slices remains a separate problem. Neither the weighted estimates nor sparsity alone settles escape.
