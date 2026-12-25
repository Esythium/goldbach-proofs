# 快捷谷数的分层筛与末端证书

一张谷表能否支持排除某组周期参数，取决于两件事。第一，步数筛保留了每个真实周期的行。第二，所有被排除的行或分支都有逐项可核验的理由。这里给出 12 道可分别证明的命题，覆盖从快捷步还原谷段、用低谷数量限制步数到检验末端整数证书的过程。末节有一个能排除和一个不能排除的算例，两者只改了下界。

**问题范围。** 这里研究正整数周期，以及从周期中截出的有限谷段。下文的每条估计都写出实际需要的端点条件。即便证明所有题，也没有给出全体谷数的排除，更没有处理无界逃逸。

| 适合的起点 | 要做的事 | 结果的用途 |
|---|---|---|
| 环上计数 | 先解 packing，再把两端预算放进 layers | 给单行步数对可承受的对数差设上限 |
| 轨道与整除 | 从 replay、crossing 入手 | 确定一段证书的真实日期、下降范围和高位整除 |
| 有理逼近 | 从 group 到 bits | 只核整数不等式即可删掉某些整组或限制末段修正 |
| 独立攻关 | layers、relative、terminal 均可直接选 | 分别交付整圈计数界、无组宽损失的相对误差界、带逐点下降的完整末端推论 |

## 背景、约定与可复用的输入

[Esm 的 C03 第 4 节](https://github.com/Esythium/math/blob/c0786207f4662c93118959e07a705c2d12beb76a/preprints/C03/body.tex#L204-L226) 是快捷谷数的公开背景。[后续周期条目](https://github.com/Esythium/math/blob/c0786207f4662c93118959e07a705c2d12beb76a/catalog/cycles.md) 可用于追查具体排除所依赖的增长、收敛和端点证书。它们提供问题来源。此处给出各命题的独立纸面推导，未复算上述项目的整套数值证书，也不采用某一谷数纪录作前提。[Hercher 的定理 14](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html) 属于进一步利用连续完整奇段的方向。只有基数界时不能擅自使用连续窗口估计。

快捷映射 $T$ 在偶数处取半，在奇数处取 $(3x+1)/2$。谷指一串偶输入之后的第一个奇数。若从这样一个点出发，先走 $k_i\ge1$ 个奇步，再走 $e_i\ge1$ 个偶步，到达下一谷，就有

$$
2^{k_i}(2^{e_i}x_{i+1}+1)=3^{k_i}(x_i+1).
$$

全文的谷表包含 $m+1$ 个正奇端点及 $m$ 条这样的等式。开弧的初点无须提供入边。闭合取 $x_m=x_0$，计算一周只数 $i<m$。最小周期中两种输入必同时出现，因为全奇步严格上升，全偶步严格下降。旋转到一次偶转奇后即可应用首题。若用非最短返回，所得谷数也会按重数增加。因此一个指定长度的本原周期问题必须用最短正返回来读表。这里没有限制奇点迭代的赋值只能取 1 和 2。[原奇弧路线第 4 节](https://github.com/Esythium/goldbach-proofs/blob/7c9445915fd4044de47845618328794ee011cdc7/research/proposals/collatz-recurrence/routes/arc.md) 中连续多个下降可同属一个升降段，两种计数要分开。

记 $K_j=\sum_{i<j}k_i,\ N_j=\sum_{i<j}(k_i+e_i)$，$K=K_m,\ p=N_m$。设

$$
G=\frac{2^p x_m}{3^K x_0},\qquad
d_i=\frac{1-(2/3)^{k_i}}{x_i}.
$$

符号 $\log$ 表自然对数。步数条带里的行号 $d$ 可正可负，其他题的整数参数均取非负整数，注明正值者不得为零。余数距离 $\operatorname{dist}(v,M)$ 是 $v$ 到最近 $M$ 的整数倍的距离。取 $r=v\bmod M$ 就是 $\min(r,M-r)$。

## 逐题推导


### 从快捷时钟得到全部谷段

`L-collatz-valley-compress`

写 $a_i=T^i(a)$。因 $a_0$ 奇、$a_{p-1}$ 偶，首次偶输入 $k$ 满足 $0<k<p$。取其后首次奇状态 $a_{k+e}$，它至迟在 $p$ 出现。奇步使状态加一后乘 $3/2$，偶步逐次取半，故有表中等式。$[0,k+e)$ 中奇输入恰为前 $k$ 个，偶转奇事件恰为最后一个。若 $k+e=p$ 即完结，否则在起点 $a_{k+e}$、长度 $p-k-e$ 的余段上重复，末输入仍偶。严格说可先对任意奇端点到奇端点且末输入偶的弧按长度强归纳，最后取两端相等。两个计数分别沿半开区间相加，日期按前段长度平移。

### 检查表格能否逐步回放

`L-collatz-valley-replay`

单段记 $x,y,k,e$。由互素性得 $x+1=2^k u$、$2^e y+1=3^k u$，其中 $u$ 为正奇数。前一段从 $2^k u-1$ 经 $2^{k-i}3^i u-1$ 到 $3^k u-1$，在 $i<k$ 时输入奇且严格递增。后一段从 $2^e y$ 经 $2^{e-i}y$ 到 $y$，在 $i<e$ 时输入偶且递减。两个公式在峰处一致。按累计时间拼接，下界保持到末端。闭合时总长正，任意时间除以总长取余后仍访问同一状态。

### 开放谷弧的精确乘积与双侧界

`L-collatz-valley-product`

记 $u_i=(2/3)^{k_i}$。段等式化为 $2^{k_i+e_i}x_{i+1}/3^{k_i}=x_i+1-u_i$。除以 $x_i$ 连乘即得 $G$，且 $0<\log(1+d_i)\le d_i<1/x_i$。另将同一式乘 $2^{N_i}/3^{K_i}$ 后相减求和，得到
$$
(G-1)x_0=\sum_{i<m}\frac{2^{N_i}}{3^{K_i}}(1-u_i)
\ \ge\ \sum_{i<m}(2/3)^{K_i}(1-u_i)=1-(2/3)^K .
$$
每个权数的下界只用 $N_i\ge K_i$。

### 用有符号行列式枚举步数

`L-collatz-valley-strip`

设 $x_m=x_0$，所有谷至少为 $X>0$，$K\le M<q$，且 $uP+vq=1$。只要 $|P\log2-q\log3|\le r$ 且 $qm/X+Mr\le(D+1)\log2$，就能在 $[-D,D]$ 中唯一找回真实步数行。取 $d=qp-PK$。由乘积界，
$$
|d|\log 2\le q\log G+K|P\log2-q\log3|<(D+1)\log2 .
$$
所以 $|d|\le D$。贝祖等式给 $-ud\equiv K\pmod q$，而 $0<K\le M<q$，故余数就是 $K$。对任意候选 $d$，其余数 $h$ 满足 $Ph\equiv-d\pmod q$，整数商永远是整除所得。因而只要一行解出 $(K,p)$ 就必有 $d=qp-PK$。对 $K,p$ 不做约分。

### 短环距集合的最优基数

`L-collatz-valley-packing`

空集直接成立。非空时选定一点，按模 $m$ 平移到 $0$，平移是双射且保持两条距离的无序对。其余点只能出现在 $j$ 与 $m-j$ 两列，$1\le j\le s$。把 $j$ 和 $m-(s+1-j)$ 配成一对，两距离为 $s+1$ 和 $m-s-1$，都大于 $s$。每对最多占一格，连原点共至多 $s+1$。连续的 $0,\ldots,s$ 取等。$m=6,s=2$ 时 $\{0,2,4\}$ 也取等，却放不进连续三格。

### 主任务一　从分弧费用推得整圈对数上界

`L-collatz-valley-layers`

给非降正门槛 $B_0,\ldots,B_r$，全谷至少为 $B_0$。每层 $l<r$ 给出 $2(s_l+1)\le m$，以及低于 $B_{l+1}$ 的两端之间长 $d$ 的弧所用奇步数上界 $C_l(d)$。若 $s_l<d<m-s_l$ 时 $C_l(d)+C_l(m-d)<K$，目标为
$$
p\log2-K\log3<\frac m{B_r}+\sum_{l<r}(s_l+1)
\left(\frac1{B_l}-\frac1{B_{l+1}}\right).
$$
闭合使 $\log G=p\log2-K\log3$。对 $A_l=\{i<m:x_i<B_{l+1}\}$，若两点之差为 $d$ 且 $s_l<d<m-s_l$，两段奇步数恰和为 $K$，但费用和小于 $K$，矛盾。配对得 $|A_l|\le s_l+1$。固定一个谷，其倒数不超过
$$
\frac1{B_r}+\sum_{l<r}\mathbf1_{i\in A_l}
\left(\frac1{B_l}-\frac1{B_{l+1}}\right).
$$
若没有命中层，谷至少为 $B_r$。否则从最早命中的层 $h$ 起全命中，右侧化为 $1/B_h$，而 $x_i\ge B_h$。交换有限求和并用差值非负，再用乘积的严格对数界。重复阈值只贡献零。

### 从分级门槛定位可整除的起跳谷

`L-collatz-valley-crossing`

取 $\tau<t\le b\le m$，全谷至少为正整数 $X$。从 $\tau$ 到 $t$ 的门槛满足 $B_{i+1}\ge RB_i$，且 $x_\tau<B_\tau$，$[t,b]$ 上的谷均至少为 $B_t$。这里 $R,H\ge1$，$3^{H-1}(X+1)\le2^HRX$。在 $[\tau,t)$ 选最后一个 $x_j<B_j$ 的位置。门槛非降，所以全部 $j<i\le b$ 都有 $x_i\ge B_{j+1}\ge RB_j>Rx_j$。设 $y=x_j$，则
$$
(3/2)^{k_j}(y+1)=2^{e_j}x_{j+1}+1>2Ry .
$$
若 $k_j\le H-1$，由 $1+1/y\le1+1/X$ 和门槛条件，左边不超过 $2Ry$。故 $k_j\ge H$，段等式与互素性给 $2^H\mid y+1$。

### 保留一次末段修正的绝对误差

`L-collatz-valley-absolute`

取 $j<b$，其中 $b=m$ 或 $m-1$。前者置 $\delta=0$，后者置 $\delta=(3^{k_b}-2^{k_b})/2^{k_b+e_b}$。定义
$$
W=2^p(x_m-\delta)3^{K_j}/(3^K2^{N_j}).
$$
假定 $0<X\le x_j$，$j<i<b$ 有 $x_i>Rx_j$，且 $H\le k_j$，$F>0$，$F2^H<3^H$，$Fm(X+1)+m<RX$。要证 $F|W-(x_j+1)|<1$。

写 $S=K_j,\ N=N_j,\ y=x_j,\ u=(2/3)^{k_j}$。若 $b=m-1$，则 $x_m-\delta=3^{k_b}x_b/2^{k_b+e_b}$，所以两种选择都给出
$$
W=(y+1-u)P,\qquad P=\prod_{j<i<b}(1+d_i).
$$
由 $P\ge1$，下侧误差至多 $u<1/F$。对 $0<c_i\le1$ 归纳得 $1-\prod c_i\le\sum(1-c_i)$，代 $c_i=(1+d_i)^{-1}$ 得 $1-P^{-1}\le m/(Ry)$。条件给 $R>Fm$ 且 $Fm(y+1)+m<Ry$，从而 $P-1\le m/(Ry-m)$。上侧误差至多 $(y+1)(P-1)<1/F$。空积取一。

### 主任务二　相对误差一次覆盖一组总步数

`L-collatz-valley-relative`

仍用 $W$ 的定义。这次只要求 $x_{j+1}$ 和 $j<i<b$ 的谷均至少为 $B>0$，并取 $n\le N_j,\ H\le k_j$。目标是找到正整数 $J$ 满足 $B|Y-2^{n+H}J|<mY$。

按上一题的恒等式，$Y=2^N W$。上侧有
$$
\frac{W-(y+1)}W\le1-P^{-1}
\le\sum_{j<i<b}\frac{d_i}{1+d_i}<m/B .
$$
最后一步即使空尾也严格，因为至多有 $m-1$ 项。下侧用 $y+1-u=2^{e_j}u x_{j+1}$，得到
$$
\frac{y+1-W}{W}\le\frac uW\le\frac1{2B}<m/B .
$$
由谷等式消去 $3^{k_j}$ 得 $2^H\mid y+1$。取 $J=2^{N-n}(y+1)/2^H$ 即可。固定 $S,n$ 时，左侧的 $Y$ 不含 $N$，同一检验同时覆盖所有允许的 $N\ge n$。这里没有近似 $G$。

### 一次修正与整组总步数的整数筛

`L-collatz-valley-group`

设 $A,d,D,\rho>0$，$0\le h\le w$，$g\le D\theta<g+2$，$\rho|\theta A/d-2^hz|<2^h$。这里 $\theta$ 可为实数，$z$ 为自然数。乘 $dD$ 后用三角不等式，
$$
\rho|gA-dD\,2^h z|
<dD\,2^h+2A\rho
\le dD\,2^w+2A\rho .
$$
若 $v=Mq+r,\ 0\le r<M$，对任意整数 $l$，当 $l\le q$ 距离 $|v-Ml|$ 至少为 $r$，否则至少为 $M-r$。取 $v=gA,\ M=dD,\ l=2^h z$。反过来，距最近倍数的距离由 $q$ 或 $q+1$ 达到，下一题要用这一点。

### 用一对互素整数排除修正项的位段

`L-collatz-valley-bits`

在上题余数结论中把分子换成 $da-c>0$。设 $0<a<A\le q$，$P,q$ 互素，$v\ge1$。检查
$$
2^v\{\rho A|qg-PD|+q(D2^w+2A\rho)\}\le D\rho .
$$
取使 $|g(da-c)-dDJ|$ 最小的整数 $J$，记 $\epsilon=qg-PD$，$t=Pa-qJ$。若 $t=0$ 则 $q\mid a$，与 $0<a<A\le q$ 矛盾。由
$$
D(dt-Pc)=q\{g(da-c)-dDJ\}-\epsilon(da-c)
$$
并用 $0<da-c\le dA$，得
$$
\rho D|dt-Pc|<d\{\rho A|\epsilon|+q(D2^w+2A\rho)\}\le dD\rho/2^v .
$$
所以 $|t-Pc/d|<2^{-v}\le1/2$，从 $t\ne0$ 得 $t\ge1$，并有 $d<2Pc$。取最近倍数距离得第二条。当 $c=0$ 时第一条已经矛盾。当 $d=2^\ell$ 且 $\ell\ge v$ 时，低 $\ell$ 位的最高 $v$ 位只能全为零或全为一。若 $\ell<v$，则必须整除。

### 主任务三　从分组整数证书和下降表排除整支

`L-collatz-valley-terminal`

给定谷表和共同下界 $X$，另有 $x_0<A$、$G\in[L,U]$。取门槛题的 $\tau<t<m$，要求高尾覆盖 $[t,m)$，并采用绝对误差题的两个数值条件。取 $K_{t-1}\le M,\ N_{t-1}\le V$，设 $D>0,\ \rho=F2^H$。若开弧未闭合，下降期限须满足 $C\le p$。证书必须对每对 $s\le M,\ s\le v\le V$ 提供 $n,w,g$，使
$$
n\le v\le n+w,\qquad
D[L,U]\,3^s/2^{n+H}\subset[g,g+2).
$$
每个命中 $\rho\operatorname{dist}(ga,D)<D2^w+2a\rho$ 的奇数 $X\le a<A$，都须在至多 $C$ 步内低于 $X$。目标是由这些条件推出矛盾。

取 $b=m-1$ 做门槛选择，得到 $\tau\le j<t$ 及 $2^H\mid y+1$，高尾仅到 $m-1$。取**无修正**的完整乘积，令 $S=K_j,\ N=N_j,\ a=x_0$。绝对误差的计算只使用 $j<i<m$ 的谷，得
$$
F|G\,3^S a/2^N-(y+1)|<1 .
$$
前缀非降，故 $S\le M,\ S\le N\le V$。用覆盖假设取该对的 $n,w,g$。取 $\theta=G3^S/2^{n+H}$，$h=N-n$，$z=(y+1)/2^H$，有 $g\le D\theta<g+2$ 且 $\rho|\theta a-2^hz|<2^h$。分组题取分母一，即知真实奇锚点 $a$ 必命中。证书给某 $u\le C$ 满足 $T^u(a)<X$。开弧有 $u\le N_m$，闭圈则可任意回放，两者均与谷表下界矛盾。

## 可以手算的末端检查

考虑 $m=2,\ \tau=0,\ t=1$，$B_0=A=38,\ B_1=114$，$R=3,\ H=5,\ F=1,\ D=1024,\ C=8$，$L=1,\ U=33/32$。这条两段路径的起点小于 38，中间谷至少为 114。末点只需满足全部谷的共同下界 $X$。取 $X=33$，另假设闭合或总时长至少为 8，并要求 $1\le G\le33/32$。门槛检查为

$$
3^4\cdot34=2754\le3168=2^5\cdot3\cdot33,\qquad
32<243,\qquad 2\cdot34+2=70<99 .
$$

因 $t-1=0$，取 $M=V=0$ 即可，唯一一对前缀为 $(0,0)$。取 $n=w=0,\ g=32$，则 $D[L,U]/2^H=[32,33]\subset[32,34)$。只剩下模 $1024$ 的距离和真正的快捷下降要核查。表中首行用来检查稍后降低 $X$ 的情形。

| $a$ | $32a\bmod1024$ | $32\operatorname{dist}(32a,1024)$ | $1024+64a$ | 核对结果 |
|---:|---:|---:|---:|---|
| 31 | 992 | 1024 | 3008 | 在 $X=33$ 时不入围 |
| 33 | 32 | 1024 | 3136 | $33\to50\to25$ |
| 35 | 96 | 3072 | 3264 | $35\to53\to80\to40\to20$ |
| 37 | 160 | 5120 | 3392 | 左侧超过容限，直接删除 |

因此 **$X=33$ 时不存在满足以上条件的两段路径**。这是带全部门槛、时长和实数区间的有限分支结论。

若其余参数不变，只把共同下界改为 $X=31$，门槛仍满足 $2592\le2976$、$66<93$。新入围的 31 给出真实开弧

$$
31\to47\to71\to107\to161\to242\to121\to182\to91.
$$

两段为 $(k,e)=(5,1),(1,1)$。此时 $G=23296/22599$，交叉相乘可验 $1<G<33/32$。前 8 步均未低于 31，故下降条件确实失败。这里的末点 $91\ne31$，没有发现非平凡周期。

同一开弧还可以核对末段修正。去掉第二段时 $\delta=(3-2)/4=1/4$，故在 $j=0$ 有

$$
W=\frac{256(91-1/4)}{729}=\frac{7744}{243}=32-\frac{32}{243}.
$$

取 $B=121,\ H=5,\ n=0,\ J=1$，可验 $121|W-32|<2W$。若把修正直接从首点 31 减去再乘 $G$，会得到不同的数。

## 下一步怎样用到真实谷数

1. **压缩步数对。** 对固定 $m$ 先给出真实奇步总量上限 $M$，再提供整条对数误差的有理包围，穷举 strip 的有符号行号。保留不同倍数。对每行证明分弧费用表有效，随后才能用 layers。若一层只得到 $2(s+1)\le m$，其计数可以直接使用，连续窗口仍需另证。
2. **把数值输入变成可验证证书。** 逐个上标记检查适用高度、弧长、入段上限以及严格取整。试加标记失败只在当前条件下产生下界。二分树需证明两侧覆盖，含边界相等时走哪一侧。各枝从自己的门槛重算前缀范围，不能借用另一枝的费用表。
3. **选择末端筛。** 对 $N$ 变化很大的高尾，先试 relative 消掉偏移宽度。若仍有幸存者，可对无修正分组用 terminal。必须扣去一条末段时，应列出其 $k,e$ 的完备范围，结合 absolute、group、bits 后逐项回放。这里给出的 terminal 只整合无修正情形，带修正分支的完整覆盖仍需单独提交。
4. **界定结论。** 即使某一谷数所有行都被排除，其他谷数仍要单独讨论。对无界谷数作统一限制，还需要能随长度控制增长及算术误差的论证。

## English summary

The clock counts maximal strings of odd shortcut inputs. A table of odd endpoints with positive odd and even block lengths supports exact replay. The three direct problems concern a layered reciprocal bound from complementary arc budgets, a relative near-integer bound independent of the group width, and a terminal rejection theorem combining integer tests with verified descents. A cardinality bound for short circular distances does not imply a containing interval. The two-block example rejects one specified branch for a common floor of 33. Lowering it to 31 admits a genuine open path. No numerical valley record or global cycle exclusion is assumed or certified here.
