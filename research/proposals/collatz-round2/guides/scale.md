# 从首入计数读出周期峰高

在正整数上令 $T(2a)=a,\ T(2a+1)=3a+2$。把一只圈的最小正周期记为 $p$，在 $0\le i<p$ 的全部状态中，$K$ 数奇输入，$M$ 取最大值，偶数也参与取最大值。本文把两个增长问题联系起来。

$$
\boxed{\ \bigl[\exists a,b\in\mathbb N,\ \forall\text{圈},\ K>b\Rightarrow M\le K^a\bigr]
\quad\Longleftrightarrow\quad
\ln(1+A(j,j))=O((\ln j)^2)\ }
$$

框内左侧的 $a,b$ 对所有圈统一。右侧的 $A(j,j)$ 正是[首入导读](https://github.com/Esythium/goldbach-proofs/blob/7c9445915fd4044de47845618328794ee011cdc7/research/proposals/collatz-recurrence/routes/return.md)所用的对角线。证明等价式无须假定任一端成立。若能把右侧的增长系数控制到下文的特定范围，还能推出所有正周期点有界。

**从哪里开始。** 熟悉有限集与自然数幂，可以先做第 1 节的截断。熟悉组合计数，可以从第 2 节的多峰求和入手。想独立完成大题，可直接选第 3 节的矩形估计、第 4 节的峰高等价、第 5 节的次指数等价或上极限换算、第 6 节的有限性判据。这 5 题各自陈述完整，以下纸笔推导给出所需论证。形式化时可重用已核验的引理，仍需证明当前命题的全部量词与边界。

## 1　只截断回返长度

对自然数 $n,r$ 定义

$$
\begin{aligned}
P_r&=\{x>0:\exists p,\ 1\le p\le r,\ T^p x=x\},\\
Y_r&=\{y:T^2 y\in P_r,\ Ty\notin P_r\},\\
I_n&=[2^n,2^{n+1})\cap\mathbb N,\qquad
A(n,r)=\#\{x\in I_n:T^n x\in Y_r\},\\
Q_j&=\ln(1+A(j,j)).
\end{aligned}
$$

$P_r$ 向前不变，故第 $n+1$ 步未通过、第 $n+2$ 步通过正好表示首次进入。还有 $Y_r\subseteq Y_s$ 对 $s\ge r$ 成立。事实上，若 $Ty$ 在某个正步数 $b$ 后回返，而 $T^2y$ 在 $a\le r$ 步回返，对后一个等式再作用 $T^{b-1}$ 即得 $T^a(Ty)=Ty$。故 $y\in Y_r$ 时，$Ty$ 根本不能是周期点。仅从 $P_r\subseteq P_s$ 不能直接推出带有否定条件的集合包含关系。

`L-collatz-scale-envelope` 取

$$
H_r=\max\bigl(\{0\}\cup(P_r\cap[3,6^r])\bigr),\qquad
D_r=\lfloor\log_3(4H_r)\rfloor,\qquad
h_r=\ln(1+H_r).
$$

$H_r=0$ 时约定 $D_r=0$。为何搜索到 $6^r$ 足够？令 $x_t=T^t x$，$w_t$ 数前 $t$ 个奇输入。偶步保持 $2^t x_t$ 不变，奇步把它改为 $3\cdot2^t x_t+2^t$。归纳得

$$
3^{w_t}x\le 2^t x_t\le3^{w_t}(x+2^t-1).
$$

有奇步时左式严格。正整数回返必含奇步，若 $x_p=x$ 且 $K=w_p$，则 $2^p-3^K$ 是正整数。从而
$$
x\le (2^p-3^K)x\le3^K(2^p-1)\le6^p.
$$

此外 $2T(u)\le4u$，在偶步恰为 $u$，逐步相乘得 $K\le p\le2K$。这里允许任意正回返。移到圈上任意点，仍有同一回返长度，前 $p$ 项的奇输入数因循环移位而不变。

所以 $H_r$ 已覆盖所有能在 $r$ 步内回返的非平凡圈，正值时就是其中最高的一只圈的峰。$r=0$ 时筛选集为空。$r\ge1$ 时由 $4\cdot 6^r<3^{2r+1}$ 得 $D_r\le2r$。当 $H_r>0$ 时 $D_r\ge2$，且 $3^{D_r}\le4H_r<3^{D_r+1}$。因此 $1+H_r\le3^{D_r}$，并有包括空集情形的统一估计

$$
0\le D_r\ln3-h_r\le\ln4. \tag{1}
$$

这里的截断常数只为后面的统一取样服务。若需更小的搜索区间，在 $2^t x_t=3^{w_t}x+B_t$ 中直接归纳 $0\le B_t\le3^t-2^t$ 即可。奇步给 $B_{t+1}=3B_t+2^t$，偶步保持 $B_t$，两者均保留此界。回返时 $x\le B_p<3^p$，所以还可用 $D_r\le r+1$。

## 2　一只圈至少贡献多少起点

### 层与末点

设 $x\in I_n$，$k=w_n$，$y=T^nx$。前 $n$ 个奇位置的每种方案都恰有一个起点。若两个起点同方案，从末端模 $1$ 同余开始逐步倒推。两像模 $2^t$ 同余且两输入同奇偶时，将像乘 2，奇分支再消去常数 1 与可逆的 3，得两输入模 $2^{t+1}$ 同余。故起点模 $2^n$ 同余，在 $I_n$ 内只能相同。两边各有 $2^n$ 个对象，遂得双射。第 $k$ 层恰有 $\binom nk$ 个起点。

还需要确定末点所在的区间。对任意非负起点有

$$
\left\lfloor T^n x/3^{w_n}\right\rfloor=\left\lfloor x/2^n\right\rfloor. \tag{2}
$$

先归纳得到将起点平移 $2^na$ 保持前 $n$ 个奇位置，且末点增加 $3^{w_n}a$。在第 $i<n$ 步，两状态差为 $2^{n-i}3^{w_i}a$，同奇偶。再对式 (2) 归纳，零步显然。证明 $n+1$ 时由平移只需处理 $x<2^{n+1}$。此时 $u=T^nx<2\cdot3^{w_n}$，若偶则折半后小于 $3^{w_n}$，若奇则 $Tu\le3^{w_n+1}-1$。归纳完成。

若 $k=0$ 则 $y=1$。若 $k>0$，奇步的像模 3 为 2，此后的折半保持不被 3 整除，式 (2) 因此给出

$$
3^k<y<2\cdot3^k,\qquad 3\nmid y. \tag{3}
$$

若 $y\in Y_r$ 且 $T^2y$ 属于平凡圈 $\{1,2\}$，必有 $r\ge2$。倒推一步且排除 $Ty\in P_r$，只剩 $Ty=4$，从而 $y=8$，不在任何可达层。其他通过的 $y$ 都有 $y\le4T^2 y\le4H_r$，故 $k\le D_r$。特别地 $D_r=0$ 给出 $A(n,r)=0$。

### 从峰出发

`L-collatz-scale-census` 令 $F_r$ 为 $P_r$ 中所有大于 2 的圈峰组成的集合。每峰只计一次，允许不同峰给出相同层。对于 $z\in F_r$，写 $d=d(z)=\lfloor\log_3(4z)\rfloor$。圈内有奇步，因此所有圈点都不被 3 整除。峰 $z$ 的圈内前驱不可能是 $2z$，必为 $(2z-1)/3$。按[首入导读第 4 节](https://github.com/Esythium/goldbach-proofs/blob/7c9445915fd4044de47845618328794ee011cdc7/research/proposals/collatz-recurrence/routes/return.md)选

$$
u=\begin{cases}
z & 4z<2\cdot3^d,\\
(2z-1)/3 & 4z\ge2\cdot3^d.
\end{cases}
\qquad y=4u.
$$

两种选择都满足 $2u>z$。第一种有 $4z>3^d$。第二种有 $4u>2z\ge3^d$ 且 $4u<8z/3<2\cdot3^d$。所以 $y$ 满足第 $d$ 层的式 (3)。$2u$ 若能回返，就与 $u$ 同圈，违反 $2u>z$。于是 $y\in Y_r$。两个不同峰若选到同一个 $y$，则同一个 $T^2y$ 属于两圈，矛盾。各峰所贡献的起点集合因此互不相交。

### 对变化的层数也有效的下界

固定满足式 (3) 的 $k,y$，记 $N_n(y)=\#\{x\in I_n:T^n x=y\}$，$q_k=2\cdot3^{k-1}$。这里只需间距计数的下侧，完整论证如下。

以 $v=y$ 开始，从末端倒读 $k$ 个正间距 $b$。每次把当前 $v$ 换成
$$
v'=(2^b v-1)/3.
$$
要求 $v'$ 是整数，且除最后一次外还须 $3\nmid v'$。这样的 $v'$ 自动是正奇数，从它出发一次奇步、再走 $b-1$ 次偶步正好到 $v$。若各间距和为 $s\le n$，把最后得到的整数再乘 $2^{n-s}$ 即得起点，共有 $k$ 个奇输入。式 (2) 与 (3) 保证起点落在 $I_n$。奇位置确定逆间距，故不同间距串不会得到相同起点。

在非末次选择中，$2^b v$ 模 9 应为 4 或 7。由于 $2,4,8,7,5,1$ 用尽模 9 单位，将正整数从 1 开始每六个一组，每组有两个可取。满足 $2^b v\equiv1\pmod3$ 的三个位置同奇偶，删去其中一个后，组内的首个位置至多为 4，第二个位置至多为 6。因此第 $i$ 个至多 $3i+1$。最后一次只限奇偶，第 $i$ 个至多 $2i$。

任取普通正间距串 $(a_1,\ldots,a_k)$，按当前 $v$ 的可取序列，自适应地取第 $\lceil a_i/3\rceil$ 个间距，末次取第 $\lceil a_k/2\rceil$ 个。所取 $b_i\le a_i+3$，末次 $b_k\le a_k+1$。因此 $\sum a_i\le n+2-3k$ 就足够。一个给定的输出串逐步决定每次的 $v$ 和所取名次，故至多对应 $q_k$ 个输入串。普通正间距的部分和是严格递增的 $k$ 元子集，从而
$$
q_k N_n(y)\ \ge\ \binom{\max(0,n+2-3k)}k. \tag{4}
$$
若预算小于 $k$，右边为零，$k=1$ 时只需末次选择。结合各峰的互斥性，得到

$$
\sum_{z\in F_r}\frac{1}{q_{d(z)}}\binom{\max(0,n+2-3d(z))}{d(z)}
\ \le\ A(n,r). \tag{5}
$$

**手算核对。** 对 $n=8,k=2,y=17$，第一个逆间距可取 $1,5,7$，对应 $v'=11,181,725$。余下预算各容纳 $4,1,1$ 种末次选择。实际起点为 $448,464,468,469,482,483$，式 (4) 给下界 $\binom42/6=1$。此例检验的是一个末点的来源数，没有假设它通过回返测试。

## 3　有限矩形的双侧界

`L-collatz-scale-profile` 固定任意 $n,r$，写 $d=D_r$。第 2 节已处理 $d=0$。若 $1\le d\le n$，取 $t=d/n$，利用 $t^k\ge t^d$ 对 $k\le d$ 成立，得到
$$
t^d A(n,r)\le t^d\sum_{k=0}^d\binom nk\le(1+t)^n\le e^d<4^d.
$$
若 $n<d\le2n$，直接用 $A(n,r)\le2^n\le2^d\le(4n/d)^d$。反向在 $n\ge12d$、$d\ge1$ 时只取式 (5) 中 $z=H_r$ 这一项。记 $m=n+2-3d\ge3n/4$，则
$$
\binom md=\prod_{i=0}^{d-1}\frac{m-i}{d-i}\ge(m/d)^d,\qquad
q_d\le3^d.
$$
每一因子的不等式用到 $m\ge d$。合起来有

$$
\begin{array}{ll}
A(n,r)\le(4n/d)^d & (1\le d\le2n),\\[2mm]
A(n,r)\ge(n/(4d))^d & (1\le d,\ 12d\le n).
\end{array}\tag{6}
$$

题面以整数乘法写这两式。若需加 1 取对数，上界的底数至少为 2，把 4 换成 8 就能吸收这个 1。特别地，对 $d=D_j>0$ 有
$$
Q_j\le d\ln(8j/d), \qquad
Q_j\ge d\ln(j/(4d))\ \ \text{当 }12d\le j. \tag{7}
$$

`L-collatz-scale-population` 则要保留式 (5) 的多峰和。给定 $k\ge1$ 和 $n\ge24r$，在 $P_r\cap[3,6^r]$ 中数满足 $4x\ge3^k$ 的点，记为集合 $S$。空集直接成立。每个非空组以所在圈的峰 $z$ 标记，组内各点都在 $z$ 的前 $r$ 个状态中，故至多 $r$ 个。其层 $d(z)$ 满足 $k\le d(z)\le2r\le n/12$。函数 $t\ln(n/(4t))$ 在 $0<t\le n/12$ 上导数至少为 $\ln3-1>0$。因此每组给式 (5) 贡献至少 $(n/(4k))^k$，得到
$$
|S|n^k\le r A(n,r)(4k)^k.
$$
这里不要求一个圈的所有状态都过高度门槛，也不假定每一层只有一个峰。

## 4　从一个样本到多项式峰高

`L-collatz-scale-sample` 给出有限回返上限内的反推。固定实数 $c,\epsilon>0$。仅对当前下标 $j$ 假设
$$
(\ln3)Q_j\le c(\ln j)^2.
$$
若 $1\le p\le j/24$，令 $d=D_p$。有 $12d\le j$，故在 $d>0$ 时由 $A(j,j)\ge A(j,p)$ 和式 (6) 得
$$
Q_j\ge d\ln(j/(4d))\ge d\ln3.
$$
先取较弱的一端，得 $d\le c(\ln j)^2/(\ln3)^2$。由此 $\ln(4d)/\ln j$ 一致趋于 0，具体可用 $\ln(4c(\ln j)^2/(\ln3)^2)/\ln j$ 作上界。取只依赖 $c,\epsilon$ 的门槛，使上界至多为 $\epsilon/(c+\epsilon)$。代回较强的一端得
$$
d\ln3\le(c+\epsilon)\ln j.
$$
若 $x>2$ 在 $p$ 步回返，则 $H_p\ge x$ 且 $d>0$，式 (1) 给 $\ln x\le d\ln3$。$x\le2$ 的情形提高同一个门槛即可。这就同时覆盖了所有 $p\le j/24$。整个论证只检验这一个 $j$ 的计数。

`L-collatz-scale-height` 证明开头的等价式。

* **从峰到表。** 若 $K>b$ 的本原圈统一满足 $M\le K^a$，则回返上限 $j$ 内这部分圈有 $M\le j^a$。其余圈用 $p\le2K\le2b$ 得 $M\le6^{2b}$，故 $D_j=O(\ln j)$。由式 (7) 或直接数前 $D_j$ 层可得 $Q_j=O((\ln j)^2)$。空层给 $Q_j=0$。
* **从表到峰。** 若 $Q_j\le C(\ln j)^2$ 最终成立，取 $c=C\ln3>0$ 和 $\epsilon=1$。对任一充分大本原圈令 $j=24p$。由 $K\le p\le2K$ 及单样本论证，$\ln M\le(c+1)\ln(48K)$。当 $K\ge48$ 时 $\ln(48K)\le2\ln K$，把 $2(c+1)$ 向上取整即得统一自然数幂。足够大的 $K$ 保证 $j$ 也超过固定门槛。

`L-collatz-scale-window` 刻画反面时允许检验很稀疏的下标。记合格条件为 $(\ln3)Q_j\le c(\ln j)^2$。若存在固定 $c>0$ 与整数 $b\ge2$，使每个充分晚的整数区间 $[n,n^b]$ 都含有一个合格下标，仍取 $n=24p$。在此区间仅选一个这样的 $j$，有
$$
\ln M\le(c+1)\ln j\le(c+1)b\ln(48K).
$$
故仍有统一幂。反向若有统一幂，前一题给出某个 $c$ 使所有充分大的下标都合格。将这两条结论取否，恰得峰高条件失败等价于对**每个** $c>0,b\ge2$ 都有任意晚的整段 $[n,n^b]$ 严格违规。单独出现无限多个违规下标无法直接推出这一整段性质。

## 5　上极限与逐项恢复

`L-collatz-scale-subexp` 描述比多项式更宽的范围。若 $\ln M=o(K)$ 对本原圈统一成立，则对任意 $\eta>0$，大 $K$ 的圈在回返上限 $j$ 内满足 $\ln M\le\eta j$，小 $K$ 的统一界与 $j$ 无关。式 (1) 给出 $D_j=o(j)$。在 $D_j>0$ 时对 $u=D_j/j$ 用式 (7)，有 $Q_j/j\le u\ln(8/u)\to0$。空层同样成立。仅用 $j^{D_j}$ 作上界，到 $D_j$ 约为 $j/\ln j$ 时就无法保证次指数。

反向利用不等式
$$
Q_{24j}\ \ge\ D_j\ln3. \tag{8}
$$
空层显然，正层由 $A(24j,24j)\ge A(24j,j)$、$D_j\le2j$ 和式 (6) 得到。因此 $Q_j=o(j)$ 蕴含 $D_j=o(j)$。以 $j=p$ 代入，非平凡圈的 $\ln M\le D_p\ln3=o(p)$，再用 $p\le2K$。这一结论允许形式增长率 $M=\exp(\sqrt K)$，没有说明这种整数圈存在。

### 不要求比较尺度单调

`L-collatz-scale-index` 给出任意实数列 $g_j\to+\infty,\ g_j=o(j)$ 的换算式
$$
\limsup_{j\to\infty}\frac{h_j}{g_j}
=
\limsup_{j\to\infty}\frac{(\ln3)Q_j}{g_j\ln(j/g_j)}. \tag{9}
$$
两端允许正无穷。题面逐个比较每个实数 $c\ge0$ 是否为两侧上极限的上界，避免把无界情形误写成有限实数极限。分母最终为正。

假定任一侧上极限至多为 $c$。若从左侧开始，用式 (1) 立即有 $D_j=o(j)$。若从右侧开始，令 $u=g_j/j$，则 $u\ln(1/u)\to0$，故 $Q_j=o(j)$，再用式 (8) 得 $D_j=o(j)$。这一处采用 $24j$ 只为得到次线性结论，从未把 $g_{24j}$ 和 $g_j$ 的大小作比较。

以下写 $d=D_j$、$L=\ln(j/g_j)$。固定 $\delta>0$，取 $t=(c+\delta)g_j/\ln3$。当 $j$ 充分大时，$d,t\le j/12$，$t>0$。式 (7) 的两个实函数关于层数在此正区间递增，下界函数的导数至少为 $\ln3-1$。在 $t$ 取值后，两者分别满足
$$
\frac{(\ln3)t\ln(j/(4t))}{g_j L}\longrightarrow c+\delta,
\qquad
\frac{(\ln3)t\ln(8j/t)}{g_j L}\longrightarrow c+\delta,
$$
因为两个对数与 $L$ 各相差固定常数。

* 若左侧上极限至多为 $c$，式 (1) 使 $d\le t$ 最终成立。上界函数即给右侧上极限至多 $c+\delta$。$d=0$ 时直接用 $Q_j=0$。
* 若右侧上极限至多为 $c$，则 $d>t$ 不可能无限次发生，否则下界函数会在这条子列上使右侧比值最终超过 $c+\delta/2$。故 $h_j\le d\ln3\le(c+\delta)g_j$ 最终成立。

令 $\delta$ 任意趋零即可，包括 $c=0$。例如 $g_j=\ln j$ 时，$L/\ln j\to1$，于是 $(\ln3)Q_j/(\ln j)^2$ 与 $h_j/\ln j$ 有相同上极限。取所有满足下述条件的非负实数 $a$。对每个 $\epsilon>0$，所有充分大 $K$ 的本原圈都有 $\ln M\le(a+\epsilon)\ln K$。这些 $a$ 的下确界就是同一个上极限，空集按 $+\infty$ 处理。确实，从圈到 $H_j$ 用 $K\le j$ 并吸收小圈常数，从 $H_p$ 到圈用 $\ln p\le\ln K+\ln2$。再如 $g_j=j^\beta$，$0<\beta<1$，式 (9) 的右侧分母恰为 $(1-\beta)j^\beta\ln j$。

### 用单个计数逐项估计

`L-collatz-scale-recover` 显式假设 $Q_j/\ln j\to+\infty$ 与 $Q_j/j\to0$。前者借式 (7) 排除任何 $D_j$ 有界的子列，后者借式 (8) 给 $D_j=o(j)$。所以 $d=D_j\to\infty$ 且 $v=\ln(j/d)\to\infty$。由式 (7)
$$
v-\ln4\le Q_j/d\le v+\ln8.
$$
特别地 $Q_j>0$ 最终成立，$\ln(j/Q_j)=v-\ln(Q_j/d)=v+O(\ln v)$。由式 (1) 有 $h_j/(d\ln3)\to1$，从而
$$
\frac{h_j\ln(j/Q_j)}{(\ln3)Q_j}\longrightarrow1.
$$
这里无需给 $Q_j$ 拟合某个固定增长率。若只有有限多个周期点，第一项假设就不成立。

## 6　多小的准多项式系数足以推出有限性

`L-collatz-scale-cutoff` 记 $F_3$ 为正周期点全体有界。可用下式检验

$$
F_3\quad\Longleftrightarrow\quad
\limsup_{j\to\infty}\frac{(\ln3)Q_j}{(\ln j)^2}\le\frac{20}{19}. \tag{10}
$$

**关键输入及严格余量。** [峰高导读](https://github.com/Esythium/goldbach-proofs/blob/7c9445915fd4044de47845618328794ee011cdc7/research/proposals/collatz-recurrence/routes/peak.md)中的全体周期点计数给出常数 $C>0,\ \rho>1,\ \rho^{20}<2^{19}$，使 $[1,2^t]$ 内正周期点数 $R_t\le C\rho^t$。为说明等号端点为何能处理，重述推导。

长度为 $2^t$ 的区间 $[1,2^t]$ 同样实现所有奇偶字各一次，理由与第 2 节相同。令 $b=12/7$，则该区间上 $\sum b^{w_t(x)}=(19/7)^t$。对满足 $2^t<4\cdot3^{w_t}$ 的输入，用 $3^{147}<2^{233}$ 得 $233(w_t+2)>147t$。故这些输入至多有 $4\rho^t$ 个，其中
$$
\rho^{233}=\frac{19^{233}}{7^{86}12^{147}}.
$$
$\rho>1$ 由 $19>12>7$ 即得。下面的整数比较核对两个严格不等式。

```python
assert 3**147 < 2**233
assert 19**(233*20) < 2**(19*233) * 7**(86*20) * 12**(147*20)
```

当 $t\ge1$，其余各点由第 1 节弧段上界给出 $T^tx<2\cdot3^{w_t}\le2^{t-1}$。限制到周期点后，$T^t$ 为单射，因为两像相等时可继续走到不小于 $t$ 的共同返回长度，恢复两起点相等。故 $R_t\le R_{t-1}+4\rho^t$。从 $R_0\le1$ 求和，可取 $C=1+4\rho/(\rho-1)$。

**与对角线合并。** 最小周期内各状态互异，否则从重合状态向前走到起点就会给出更短的正返回。取最小的 $t$ 使 $M\le2^t$，有 $2^t<2M$。令 $\theta=\ln\rho/\ln2<19/20$，则
$$
K\le p\le R_t\le C(2M)^\theta.
$$
假定式 (10) 右侧，取固定 $\epsilon>0$ 使 $\theta(20/19+2\epsilon)<1$。对任一充分大的本原圈，在 $j=24p$ 处取 $c=20/19+\epsilon$，套用第 4 节的单样本推导，得
$$
\ln M\le(20/19+2\epsilon)\ln(48K).
$$
代入前一式即得 $(1-\theta(20/19+2\epsilon))\ln K\le O(1)$，故 $K$ 有界。每个正周期点都有最小正回返，取该周期，利用 $p\le2K$ 和 $x\le6^p$ 得全部点的共同上界。反向若 $F_3$ 成立，则 $D_j$ 有界，式 (7) 给 $Q_j=O(\ln j)$。

因此式 (10) 的非严格前提已经足够。一旦成立，其实比值趋于 0，正好等于 $20/19$ 的上极限随之被排除。只用固定常数下 $M^{19}\le cK^{20}$ 的结论不能吸收随 $K$ 缓慢增长的因子，必须保留 $\theta<19/20$ 中的严格余量。

## 证据范围与下一步

首入表、峰前驱的两种选法来自以上固定版本的首入导读，轨道估计与严格尾界来自固定版本的峰高导读。本页将反向间距编号用于随回返上限变化的峰，给出了有限矩形估计、原对角线的增长换算和阈值判据。各项均是供复核和形式化的纸笔推导，无新颖性或同行评审主张。

最直接的未解工作是独立控制原对角线 $A(j,j)$。对某个固定 $b\ge2$，若能在每个充分晚的 $[n,n^b]$ 找到一项满足同一准多项式界，已足够得到多项式峰高。若要用式 (10) 推出有限性，则还需控制系数及其适用的下标范围。固定一个可达末点求渐近，无法单独限制更高的新圈何时进入。即使得到了有限性，还需要排除有限多个非平凡圈，并另行处理不重复轨道。

## English summary

For the shortcut map, count starts in $[2^n,2^{n+1})$ that first enter cycles of period at most $r$ exactly at step $n+2$. Let $H_r$ be the largest nontrivial cycle peak under that cap, or zero if absent. Put $d=\lfloor\log_3(4H_r)\rfloor$ for positive peaks and zero otherwise. We have $d\le2r$. If $d>0$ and $n\ge12d$, ranking inverse gaps gives $(n/(4d))^d\le A(n,r)\le(4n/d)^d$. At $n=24r$ this supplies a uniform lower bound even for a newly included cycle.

A common eventual polynomial bound on peak height in the odd count is equivalent to $Q_j=\ln(1+A(j,j))=O((\ln j)^2)$. Equation (9) compares exact upper growth rates on arbitrary divergent sublinear scales. Equation (10) uses the strict periodic-point counting margin to show that a normalized limsup at most $20/19$ would force bounded periodic points, hence an actual limsup of zero. The underlying growth conjectures remain unresolved.
