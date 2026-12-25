# 前驱盆地的三项估计

给定一个正整数 $t$，哪些起点能走到它？三道原题分别要求控制整段起点的相遇率、前缀访问人数的拟合误差，以及每个指定奇目标的前驱人数。下面给出可分开验证的纸面论证。带前提的结论只证明相应蕴含，前提列在各题命题中。这里没有假设所有起点都能到达 1。

| 研究目标 | 适合先做的部分 | 可直接尝试的难题 | 仍需独立补足 |
|---|---|---|---|
| `L-collatz-basin-anchor` | 由两次平移恢复奇步数，数任意窗口 | 把整段余类估计送到实际网格，保留误差率 | 适用于增长段长的同步估计 |
| `L-collatz-basin-affine-fit` | 数相邻标记变化，去掉对数格长 | 证明旋转差变差界、旋转振幅界或整条割线估计 | 相邻同步和对数分离 |
| `L-collatz-basin-unit-density` | 找无正返回前驱，解码逆路径 | 证明无条件三次方界、词权二阶矩或平滑权到正密度的蕴含 | 指定目标的加权下界，或直接移植正密度证明 |

**阅读约定。** 快捷映射 $T$ 在偶数处减半，在奇数 $n$ 处取 $(3n+1)/2$。令 $f_t(n)$ 为存在 $j\ge0$ 使 $T^j(n)=t$ 的标记，$F(t,y)=\sum_{n=1}^y f_t(n)$。因此 $f_t(t)=1$，而 $n>t$ 时 $f_t(n)=f_t(T(n))$。所有最终访问的计数都是按不同起点计。用经典逻辑定义标记无需决定某条轨道是否永远不命中。除标明底数外，$\log$ 表示自然对数。

## 一、从余类到任意整数窗口

### 一处相遇能否代表一整个余类

`L-collatz-grid-two-lifts` 固定步数 $h$ 和段长 $\ell$。从 $n$ 起的 $\ell$ 个起点与 $n$ 在时刻 $h$ 同终点，称为弱相遇。若还要求前 $h$ 个输入的奇数个数相同，称为强相遇。令 $q_j(n)$ 为时刻 $0,\ldots,j-1$ 的奇输入数，$P=2^h$。对 $0\le j\le h$ 归纳可得

$$
T^j(n+wP)=T^j(n)+w\,2^{h-j}3^{q_j(n)}.
$$

当 $j<h$ 时增量是偶数，下一步的分支相同，奇分支额外乘 3。对每个偏移 $i<\ell$，时刻 $h$ 的两个终点是平移次数 $w$ 的一次函数。如果在两个不同的非负整数 $u,v$ 处都相同，转入整数环相减即得两斜率相同。于是奇输入数和原始终点分别相同。反向从同斜率、同截距立得任意次平移的弱相遇。$\ell=0$ 时全称条件真，$h=0$ 时斜率皆为 1。

**手算反例。** 在 $h=10$ 时，7 和 8 的终点都是 2，奇输入数分别为 5 和 4。取 $w=1$，1031 的终点是 $2+3^5=245$，1032 的终点是 $2+3^4=83$。仅在余类代表上记录终点会遗漏这类失败。

### 同一坏类最多豁免一次

`L-collatz-grid-interval-count` 令 $B(h,\ell)$ 数 $[0,P)$ 中强相遇失败的锚点，$W$ 数 $[a,a+m)$ 中弱相遇失败的锚点。写 $d=\lfloor m/P\rfloor$。将区间切成 $d$ 个完整周期和一段长度小于 $P$ 的余段。整周期中取模单射且恰有 $P$ 个数，余段内取模仍单射。每个余类恰有 $d$ 或 $d+1$ 个代表。好类不贡献失败，坏类至多有一个代表弱相遇，故

$$
\max(d-1,0)\,B(h,\ell)\le W\le(d+1)\,B(h,\ell).
$$

原导读对余段使用 $P$。这里将误差缩小为 $B$，还给出了反向检验。$m<P$ 时下界必须截为零。

### 原网格的定量误差

`L-collatz-grid-anchor-rate` 明确假设存在 $C>0$ 使全部正整数 $h,\ell$ 满足

$$
B(h,\ell)/2^h\le C(1+\log \ell)^4/\sqrt h .
$$

这是 [Weaver 定理 1 所用的整段同步方向](https://rstation.ai/problems/collatz/papers/124/v1)在本题需要的有限余类形式。若从二进整数 Haar 测度出发，仍须证明事件在每个模 $2^h$ 的类上恒定，并把测度归一到 $2^{-h}$。原题要求的整段同步不能由一对相邻点的渐近式直接代替。

取 $z=\log X$，$h=\lfloor z/(2\log 2)\rfloor$，$L=\lceil\exp(z^{1/9})\rceil$，$K=\lfloor\lfloor2X/z^{1/10}\rfloor/L\rfloor$，$M=KL$。依次扣去实数下整和整数除法的余数，有
$$
2X/z^{1/10}-1-L < M\le 2X/z^{1/10}.
$$
充分大时 $L\le 2\exp(z^{1/9})\le\sqrt X$，故 $X/z^{1/10}\le M\le X$，且 $K,L>0$。令 $a=X+1,m=(K-1)L,\ell=2L$。上面的窗口上界给出
$$
\frac{L+W}{M}\le \frac{L+2^h}{M}+\frac{B(h,2L)}{2^h}
\ll \frac{z^{1/10}}{\sqrt X}+z^{4/9-1/2}\ll z^{-1/18}.
$$
这里 $h\ge z/(4\log 2)$ 最终成立，而 $2^h\le\sqrt X$。所有常数可在选 $t$ 之前确定。为保证 $t2^h\le X$，再取 $X\ge t^2$。最后令误差小于指定正数，即得到原锚点题所需的量词。

## 二、从两个相邻起点到整条前缀割线

这一部分改用有理逼近和有限分部求和处理[原盆地导读](https://github.com/Esythium/goldbach-proofs/blob/7c9445915fd4044de47845618328794ee011cdc7/research/proposals/collatz-recurrence/routes/basin.md)中用频率平滑处理的步骤。目标是得到指数 $1/9>1/10$。各题都可从自身定义出发，不要求预先形式化傅里叶分析。

### 相邻变化的计数

`L-collatz-grid-label-changes` 只假设 $B(h,2)\le C2^h/\sqrt h$ 对每个正 $h$ 成立。固定 $0<t<U$，令 $V$ 为 $U\le n<6U$ 中 $f_t(n)\ne f_t(n+1)$ 的次数。每一步有 $n\le 2T(n)$，故 $t2^h<U$ 时，从 $[U,6U]$ 出发不可能在 $h$ 步内访问 $t$。终点相同就有相同的后续访问标记。

令 $r=U/t$。若 $r\ge4$，取 $h=\lfloor(\log_2 r)/2\rfloor\ge(\log_2r)/4$，则 $2^h\le\sqrt r<r$。用窗口上界可得 $V\le (5U/2^h+1)B(h,2)$。若 $1<r<4$，直接用 $V\le5U$。另有 $\sqrt{\log r}\le U$。合并给出绝对常数倍的估计
$$
(V+1)\sqrt{\log(U/t)}\ll U .
$$
常数可依赖同步前提中的 $C$。加 1 使后续振幅题可以直接使用严格正的上界。

### 将整数标记写成一圈折线

`L-collatz-grid-log-variation` 是不带同步假设的确定性题。令 $b_n=\log_2(n/U)$，$U\le n\le2U$。令 $G_U(0)=0$，在 $[b_n,b_{n+1}]$ 上的斜率为 $f_t(n)$。定义中的 $\min(x,b_{n+1})-\min(x,b_n)$ 正是截至 $x$ 的格长。设 $\mu_U=G_U(1)$，把 $H_U(x)=G_U(x)-x\mu_U$ 从 $[0,1]$ 作周期 1 延拓。两端取值均为零，且 $0\le\mu_U\le1$。斜率的绝对值至多 1，跨过整数时切段即得全局利普希茨界。

考察 $D(x)=H_U(x+\alpha)-H_U(x)$，$\alpha=\log_2 3$。在 $[0,1)$ 中把原格、平移后的格和整数接缝全部切开。取小段内一点，记 $y=U2^x$，$n=\lfloor y\rfloor$，旋转后对应的整数为 $m=\lfloor3y/2^j\rfloor$，其中 $j=\lfloor x+\alpha\rfloor\in\{1,2\}$。由取整得
$$
3n-3\le2^jm\le3n+2.
$$
由于 $m,n\ge U>t$，有 $f_t(m)=f_t(2^jm)$，$f_t(n)=f_t(2n)$，$f_t(2n+1)=f_t(3n+2)$。故当 $D$ 的斜率非零时，要么 $2n$ 与 $2n+1$ 之间有变化，要么 $[3n-3,3n+2]$ 有变化。两类边都在 $[U,6U]$ 内，因为 $U\ge2$。固定左端点 $r$ 的一条变化边，方程 $r=2n$ 至多给一个 $n$，不等式 $3n-3\le r\le3n+1$ 至多给两个 $n$。

因此非零斜率所占部分被至多 $3V$ 个原格覆盖。原格宽 $\log(1+1/n)/\log 2\le2/U$，$D$ 的斜率绝对值至多 1。将任意有限分割按照这些端点细分，先用三角不等式，再逐格相加，得总变差至多 $6V/U$。对跨整数的跨度至多 1 的分割，在整数处切开并利用周期性移回 $[0,1]$，两段内部不交。比较尺度 $U$ 与 $2U$ 的斜率时，$\lfloor2y\rfloor$ 只能为 $2n$ 或 $2n+1$，故 $|\mu_{2U}-\mu_U|\le2V/U$。

### 一个分母上的旋转和

`L-collatz-grid-rational-block` 是 Denjoy–Koksma 型的辅助估计。只用周期、利普希茨界和有限分割就能证明。设 $H$ 周期为 1 且为 1 利普希茨函数，$D(x)=H(x+a)-H(x)$ 在任何单位区间的总变差至多 $d$。令 $\gcd(p,q)=1$，$q\ge1$，$|qa-p|\le1/q$。对每个初相 $x$，
$$
S_q(x)=\sum_{i=0}^{q-1}D(x+ia)=H(x+qa)-H(x).
$$

按 $ip\bmod q$ 重排后，周期性允许将每个采样点移到相应 $x+j/q$ 的 $1/q$ 以内，因为 $|i(a-p/q)|\le 1/q$。取另一初相 $y$，把 $q(y-x)$ 的整数部分移入其网格下标，循环重排。两个采样点都落入
$$
[x+(j-1)/q,\ x+(j+2)/q].
$$
连接两点并在网格边界切开，按左、中、右三格分组。每组来自相邻且内部不交的 $q$ 个小格，跨度不超过 1。将每格内所取线段的端点依次放入非降分割，每组贡献至多 $d$。于是 $|S_q(x)-S_q(y)|\le3d$。即使 $q=1$，分组仍成立。

取 $y=x+kqa$，在 $0\le k<M$ 上平均。第二项的平均是 $(H(x+Mqa)-H(x))/M$。用周期性把两点移到 $[0,1)$，再用利普希茨界，得其绝对值至多 $1/M$。令 $M$ 无界得到 $|S_q(x)|\le3d$，足以交付命题中的 $4d$，也覆盖 $d=0$。

### 从好分母到任意平移

`L-collatz-grid-rotation-modulus` 的独立输入是存在 $c>0$ 使所有正整数 $q$ 和整数 $p$ 满足 $|qa-p|\ge c q^{-9/2}$。设 $0<d\le1$。给定长度 $m\ge1$，将 $0,a,\ldots,ma$ 的小数部分放进 $m$ 个等长格，取同格两点相减并约分，得互素 $p,q$ 且
$$
(cm)^{2/9}\le q\le m,\qquad |qa-p|\le1/m\le1/q .
$$
约分只会缩小线性形式的绝对值。把 $m$ 写成 $kq+r$，$0\le r<q$。若 $q>m/2$，则 $k=1$ 且 $r<m/2$。若 $q\le m/2$，则 $r<q\le m/2$。完整块的总误差至多 $4c^{-2/9}d\,m^{7/9}$。以
$$
A=\frac{4c^{-2/9}}{1-2^{-7/9}}
$$
作强归纳，得到任意初相上 $|H(x+ma)-H(x)|\le A d\,m^{7/9}$，$m=0$ 的基例为零。

再取 $M=\lceil1/d\rceil$，对 $M$ 选上述 $q$。前 $q$ 个 $ia$ 的小数部分可逐一配给 $j/q$，模 1 误差至多 $1/M$。对任意 $y-x$，先找距离小于等于 $1/q$ 的网格点，再以对应的 $ia$ 代替。用周期性与利普希茨界补差，得到
$$
|H(y)-H(x)|\le A d\,M^{7/9}+1/q+1/M\ll_c d^{2/9}.
$$
若只逐步累加 $d$，总损失会达到 $Md$。完整分母块上的抵消在这里有实质作用。

### 去掉格长并拼合各尺度

`L-collatz-grid-remove-log-weight` 令 $\lambda_n=b_{n+1}-b_n$。在 $U\le j\le2U$ 处，$A_j=\sum_{n=U}^{j-1}\lambda_n(f_t(n)-\mu_U)=H_U(b_j)$。最右端点 $b_{2U}=1$ 回到 0，此时 $A_{2U}=0$。假设 $|H_U|\le d$。因为 $\log(1+1/n)\ge1/(n+1)$ 且 $\log 2\le1$，倒数 $w_n=1/\lambda_n$ 递增并且不超过 $2U$。对 $y>U$ 展开
$$
\sum_{n=U}^{y-1}(f_t(n)-\mu_U)=w_{y-1}A_y-\sum_{n=U+1}^{y-1}(w_n-w_{n-1})A_n.
$$
两项各不超过 $2Ud$，$y=U$ 时和为空。这一步不需 $t<U$。

`L-collatz-grid-affine-rate` 要求从相邻同步和 $\log_2 3$ 的 $9/2$ 分离条件直接推出前缀割线估计。两者都是显式假设。固定 $t>0$，取 $X$ 足够大使 $X\ge t^4$。只处理二次幂 $U$ 满足 $\sqrt X\le U\le2X$ 的半开区间 $[U,2U)$。这时 $\log(U/t)\ge(\log X)/4$。上面各步依次给出
$$
(V+1)/U\ll z^{-1/2},\quad
\operatorname{Var}(D)\le d=C_1z^{-1/2},\quad
\sup|H_U|\ll z^{-1/9},\quad
|\mu_{2U}-\mu_U|\ll z^{-1/2}.
$$
可先固定 $C_1>0$ 再使 $d\le1$。振幅界用于 $H_U(0)=0$。去掉格长后，每个尺度内任一截断相对于 $\mu_U$ 的误差为 $O(Uz^{-1/9})$。

取不超过 $2X$ 的最大二次幂 $U_*$。以 $\mu_{U_*}$ 为共同斜率，对于 $U=2^{-j}U_*$ 另付 $O(jUz^{-1/2})$。由 $\sum_{j\ge0}(j+1)2^{-j}=4$ 得总误差 $O(Xz^{-1/9})$。较小的起点不足 $2\sqrt X$ 个，可以全部计入误差。闭前缀 $[1,y]$ 在最后一段使用右端点 $y+1$ 的半开截断。将 $y=2X$ 的估计乘 $y/(2X)$ 再相减，给出
$$
\left|F(t,y)-y\frac{F(t,2X)}{2X}\right|\ll X z^{-1/9}\qquad(0\le y\le2X).
$$
常数只依赖两个输入的常数，生效高度可依赖 $t$。除以 $KL$ 后至多为常数乘 $z^{-1/90}$，因此可直接选截距 0。

## 三、固定目标、无重复前驱与加权计数

### 在 6 步以内离开回返环

`L-collatz-grid-fresh-root` 设 $t$ 为奇单位，即正奇数且 $3\nmid t$。考察 $3s+1=2^e t$。在 $e=1,\ldots,6$ 时，$2^et\bmod9$ 遍历 $1,2,4,5,7,8$。取余数 4 与 7，得到两个不同的正奇单位 $s$。它们均小于 $22t$，到 $t$ 之间的中间点依次为 $2^{e-1}t,\ldots,2t$，都是偶数。

这两个前驱至多一个有正返回。否则设 $e_1<e_2$，从第二个前驱走 $e_2-e_1$ 步得到偶数 $u$。它与第一个奇前驱都是周期点，且走 $e_1$ 步后同为 $t$。取两个返回时间的正公倍数，放大到至少 $e_1$，在 $t$ 后补齐剩余步数会推出 $u$ 等于奇前驱，矛盾。这个证明不需要预先分类所有周期。

**例子。** $t=1$ 时可取 $e=2,4$，分别给出 1 和 5。第一个点有正返回，第二个点走 $5\to8\to4\to2\to1$ 后留在 $\{1,2\}$。因此在去重前直接把目标 1 当成无返回根会出错。

### 只取三个分支的无条件下界

`L-collatz-grid-cubic-count` 用 $N(t,X)$ 计数 $[1,X]$ 中访问 $t$ 的奇起点。先对无正返回的奇单位 $s$ 证明
$$
X\ge s \ \Longrightarrow\ X\le342s\,N(s,X)^3 .
$$
固定 $X$，对 $N(s,X)$ 作强归纳，允许目标 $s$ 随归纳改变。若 $X<342s$，只数 $s$ 本身即可。否则取前述两个指数 $e_1<e_2$，再取 $e_1+6$。因前两指数同奇偶且不超过 6，有 $e_1\le4$。第三个指数仍给出奇单位。对应前驱 $u_i$ 依次小于 $6s,22s,342s$，均在 $[1,X]$。

每个 $u_i$ 都无正返回，否则后续的 $s$ 也有正返回。三组前驱集都属于 $s$ 的前驱集，且都不含 $s$。若一个起点访问两个不同 $u_i$，沿两条短段得到两次到达 $s$ 的时刻。时刻不同会使 $s$ 正返回，时刻相同则较短段的奇起点落在较长段的偶数内部，均矛盾。因此各子计数 $N_i$ 都严格小于 $N=N(s,X)$，且 $\sum N_i<N$。

取 $a=(8,5,2)$，$b=(6,22,342)$。至少有一项满足 $15N_i\le a_iN$。用该项归纳并注意
$$
b_i a_i^3\in\{3072,2750,2736\},\qquad 15^3=3375.
$$
于是 $X\le342u_iN_i^3\le342sN^3$。这个归纳按计数下降，避免了某个奇前驱小于 $s$ 时按高度比归纳的困难。

最后选访问 $t$ 的无正返回 $s\le22t$。若 $X\ge s$，用 $N(s,X)\le N(t,X)$。若 $t\le X<s$，只数 $t$。合并得 $X\le7524t\,N(t,X)^3$。这给出全高度的立方根增长，允许 $N(t,X)/X$ 趋零。[指定目标正密度结果](https://github.com/AxiomMath/CollatzPositiveDensity/blob/c2e1f71e5ac8f54292d633cda70d23853c4e2c42/CollatzPosDens/Main/EndpointNotThreeDvd.lean#L48-L61)所要求的渐近线性增长更强。

### 从一个同余恢复一条真路径

`L-collatz-grid-decode-word` 用正整数词 $w$ 依次记录相邻奇点之间的快捷步数，最左项先走。记 $k(w)$ 为长度，$S(w)$ 为元素和。此处 $B$ 改指词的整数偏移量，
$$
B(\varnothing)=0,\qquad B(e::v)=3^{k(v)}+2^e B(v).
$$
定义中的右折叠同时计算 $(3^{k(w)},B(w))$。固定正奇数 $y$，要求
$$
2^{S(w)}y\equiv B(w)\pmod {3^{k(w)}}.
$$
空词给出 $x=y$。对 $w=e::v$，把同余降到模 $3^{k(v)}$ 并消去 $2^e$，归纳得正奇数 $z$，满足 $3^{k(v)}z+B(v)=2^{S(v)}y$。将等式代回原同余，消去 $3^{k(v)}$ 得 $2^ez\equiv1\bmod3$。由于 $e>0$ 且 $z>0$，这个偶数至少为 4。因此 $x=(2^e z-1)/3$ 为正奇数，且
$$
3^{k(w)}x+B(w)=2^{S(w)}y,\qquad T^{S(w)}x=y.
$$
若要证明唯一性，先说明对每个合法词上式的 $x$ 由线性等式唯一确定。对同 $x,y,S$ 的另一个词重复解码，若 $S>0$，两个首项都必须是从 $x$ 起第一次再遇奇数的步数，故相同。剥去首项后继续归纳。$S=0$ 时两词必为空。

例如 $w=(1,3)$，$k=2,S=4,B=5$。取 $y=11$，则 $x=(16\cdot11-5)/9=19$，轨道为 $19\to29\to44\to22\to11$。若换成同一个周期点 $y=1$，空词与 $(2)$ 都给出 $x=1$。不同总时长的唯一性确实还需要条件。

### 余类重叠与二阶矩

`L-collatz-grid-word-energy` 允许一个有限词集 $W$ 的长度各不相同，均不超过 $D$。在 $0\le i<3^D$ 上取目标 $2i+1$，对通过同余的词累加 $3^{k(w)}p(w)$ 得 $A_i$。因 $2^{S(w)+1}$ 在模 $3^{k(w)}$ 下可逆，每个词恰选中一个 $i$ 的余类。它在整段中有 $3^{D-k(w)}$ 个代表，故 $\operatorname{mean} A=\sum p(w)$。

对有序词对 $u,v$ 设 $m=\min(k(u),k(v))$。两同余取交时，较深的余类必须在较浅层与另一类一致，等价于
$$
2^{S(v)}B(u)\equiv2^{S(u)}B(v)\pmod{3^m}.
$$
相容时交集有 $3^{D-\max(k(u),k(v))}$ 个代表，否则为空。平方展开、交换有限和、乘回权重即得
$$
\operatorname{mean} A^2=\sum_{\text{相容有序对 }u,v}3^{m}p(u)p(v).
$$
此恒等式对实权成立，不需要概率独立性。空词对应模 1 的唯一余类。

取 $D=2$，$W=\{(1),(1,3)\}$，两权均为 1。依 $i$ 递增得到 $A=(0,0,3,0,0,12,0,0,3)$，均值为 2，均方为 18。右端为 $3+3+3+9=18$。这个算例说明同余相容时交叉项不可删去。若用此式评估下面的平滑权，可对每个词取 $p(w)=3^{-k(w)}$ 乘其平滑权。全周期平均本身并未固定某个目标。

### 将平滑下界传到硬截断

`L-collatz-grid-smooth-density` 给出一个条件判据。对每个无正返回的奇单位 $s$，假设存在 $c>0$，使每个充分大的整数 $Y$ 都能取一个有限词集。每个词对 $s$ 通过上述同余，并且
$$
\sum_w \left(\frac{Y}{Y+2^{S(w)}/3^{k(w)}}\right)^2\ge cY.
$$
这个特定权的下界是独立前提。它借鉴[前驱正密度论文](https://www.proofatlas.ai/papers/positive-lower-density-collatz-predecessors/paper-v1.pdf)中无返回前驱和去重的思路。这里不把所选权的下界归给该论文。

给定奇单位 $t$，取访问 $t$ 的无正返回前驱 $s$。由解码，词对应的正奇起点满足 $x\le s\,2^{S(w)}/3^{k(w)}$。同一个 $x$ 若在两个不同总时长到达 $s$，就会使 $s$ 正返回。相同总时长已由解码唯一性处理。因此不同词给出不同起点。

选正整数 $A>2s^2/c$，只考虑 $Y\ge1$。对 $x>AY$ 的词，权至多为 $(sY/x)^2$。对有限集中的最大起点取上界 $J\ge AY$，用
$$
\sum_{AY<x\le J}\frac1{x^2}\le
\sum_{AY<x\le J}\left(\frac1{x-1}-\frac1x\right)\le\frac1{AY}
$$
得到尾部总权至多 $s^2Y/A<cY/2$。余下的单项权至多 1，所以 $N(t,AY)\ge cY/2$。对充分大 $X$ 取 $Y=\lfloor X/A\rfloor\ge X/(2A)$，得 $N(t,X)\ge cX/(4A)$。计入所有正起点后即为原指定目标正密度题的结论。证明仅需有限和，允许词集随尺度改变。

## 交付范围与后续工作

- 同步方向应区分固定两点与增长段长。有限计数题提供两种估计共享的余类转换。若在指定长度上找到反例，要逐项核对步数、奇输入计数和常数的全称范围。
- 旋转方向的 [P003 前缀拟合研究稿](https://eggtea.org/math-collab/library/P003/insights/I386c6ccd3247489b9e63095961316a1f) 和[原导读](https://github.com/Esythium/goldbach-proofs/blob/7c9445915fd4044de47845618328794ee011cdc7/research/proposals/collatz-recurrence/routes/basin.md)给出背景。若从 [Wu 与 Wang 的对数下界](https://doi.org/10.1016/j.jnt.2014.03.007)移植分离输入，须明确适用系数、足够大范围以及小分母的补证。这里只需 $9/2$ 指数。全篇的有限分割证明可独立于该输入检查。
- 逆树方向可先按同余重叠控制波动，再研究指定奇单位的例外。全目标平均、立方根下界与固定目标正密度是不同交付。对某种加权方案的否定只约束使用该前提的推理。即使三道原题全部完成，仍需另行解决[分格研究稿](https://eggtea.org/math-collab/library/P003/insights/Id4498dc857724ff1a7ae589aac2e0be5)中怎样为足够多格找到真实访问者的问题。

**English summary.** The finite lifting test counts weak endpoint failures on arbitrary intervals using strong residue failures. The grid rate assumes a growing-block synchronization bound. A separate route from pair synchronization and logarithmic separation to an affine prefix estimate uses piecewise linear primitives, rational rotation blocks and finite summation by parts. The inverse tree gives an unconditional cube-root lower bound for odd starts. A word congruence decodes genuine paths, and a second-moment identity tracks their overlap across odd targets. Positive density for a fixed target follows here only under the stated smooth mass bound. These arguments do not supply near-full coverage.
