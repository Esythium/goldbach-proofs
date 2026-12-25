# 一只圈的高峰与许多圈的时钟

**一个可以直接检验的限制**　取快捷映射的正整数本原圈，令 $m,M$ 是含偶点在内的最低点、最高点，$A$ 是最小正周期，$K$ 是一周内的奇输入数。写 $\alpha=\log_2 3,\ \gamma=\alpha-1,\ \Delta=A-\alpha K$。只用有限计数、对数和有理逼近，可以得到

$$
 6(\ln 2)^2 m\Delta+\frac{\log_2(M/m)}{\gamma}
 \le (1+o(1))K \qquad(K\to\infty).
$$

要研究多次爬升，只要所取的区间互不重叠、个数为 $o(K)$，可以把分子换为各段净升的正部之和。若 $m$ 与 $K^2$ 同阶且 $M^{10}\ge 2^K$，还能在同一峰的上、下两侧计入消耗。其中每个上坡偶步耗去 $1/\gamma$，每个下坡奇步耗去 $1$。这种限制给出了可检验的必要条件，仍允许很高的峰。

**另一个计数问题**　把一只圈的整数对 $(A,K)$ 称为时钟。许多不同圈可能共用一个时钟，一条有理射线上又可能有多个时钟。本页给出无条件的漂移总量和两类时钟计数。另假设迭代足够久后不同像对的数量有统一上界，还能控制任意平移区间内的周期点、多区间里的单圈集中度和删去至多一条方向后的圈数。

| 入口 | 需要完成的工作 | 适合先核验的细节 |
|---|---|---|
| 整圈证明 | `L-collatz-ridge-variation`、`L-collatz-ridge-square` | 切口可在看完整圈后选，每个高尾和它的补集只能各算一次 |
| 多圈证明 | `L-collatz-ridge-moment`、`L-collatz-ridge-clocks` | 严格指数差、圈间不相交、每个公因数组的常数项 |
| 单独做一段 | `L-collatz-ridge-arc`、`L-collatz-ridge-grid` | 奇日编号和真实日期分开，局部对数修正累加 |
| 较短的题 | `L-collatz-ridge-wedge`、`L-collatz-ridge-packing` | 一个用两种间距，一个用共同迭代时刻。后者有显式假设 |

以下是供独立核验的纸笔证明。每个结论的形式化都须处理题面给出的完整量词。附加的像对上界只出现在第 2 节的三题及第 4 节末两题中。

## 1　约定和共同事实

令 $T(x)$ 在偶数处为 $x/2$，在奇数处为 $(3x+1)/2$，包括 $T(0)=0$。令 $x_i=T^i x$，取 $x$ 为正整数。日期 $i$ 的奇偶一概由 $x_i$ 决定。$w_i$ 数 $[0,i)$ 的奇日，$h_i=\log_2 x_i$。对于真正的圈，写 $K=w_A$，并将 $x_i$ 周期延拓到以后的各日。最小点标记的圈可写成一对 $(m,A)$。若两只圈有公共状态，沿正向反复走会依次看到这两圈中的全部状态，故它们相同。最小周期内各状态互异，否则在重复处接着走就会得到更小正返回时间。

用 $E[s,e)$ 表示日期从 $s$ 到 $e-1$ 的修正之和，奇日加 $\log_2(1+1/(3x_i))$，偶日加 $0$。由每步的真实对数增量相加，

$$
 h_e-h_s=\alpha(w_e-w_s)-(e-s)+E[s,e),\qquad
 E[0,A)=\Delta.
$$

一圈全偶将严格下降，故 $K\ge1$、$\Delta>0$。长度至多 $A$ 的弧即便跨缝也有 $0\le E[s,e)\le\Delta$。用 $\ln(1+u)\le u$ 得

$$
 3(\ln 2)\Delta\le\sum_{0\le i<A,\ x_i\ {\rm odd}} \frac1{x_i}
 \le 1+\ln K.
 \tag{1}
$$

末步把 $K$ 个不同正整数升序排列。特别地 $\Delta/K\to0$，这里无需整圈漂移本身趋零。下文所有有限族的上界都与样本选取无关。证明总量只需对有限族证明统一界。

## 2　从像对数到平移区间和低峰

本节统一以 **H** 为条件。写 $q=46583/50000=0.93166$。存在统一 $U>0$，对整数 $u\ge0,\ Y\ge2$ 和每个整数 $t\ge(241/20)\log_2(2Y)$，有

$$
 \#\{(T^t z,w_t(z)):u\le z<u+Y\}\le UY^q.
 \tag{H}
$$

$w_t(z)$ 从 $z$ 起数前 $t$ 个输入。H 是题面中的明确前提，不要求证明这个估计。其计数对象是不同的二元组。一个二元组可以对应许多普通起点。

**`L-collatz-ridge-packing`**　固定区间后取一个合格的整数 $t$。设两周期点有相同 $t$ 步像，正返回长度分别为 $a,b$。再走 $(t+1)ab-t$ 步即知原来相同，故在所有周期点的并集上，选取该像对的映射是单射。于是区间内的正周期点数至多 $VY^q$，$V=\max(1,U)$ 同时处理 $Y=1$。若先逐圈计再相加，可能会丢掉常数的统一性。

**`L-collatz-ridge-cover`**　取一只本原圈及有限组区间 $[u_j,u_j+Y_j)$。零长度删去。最小周期内状态不同，所以并集中该圈的日期数不超过 $V\sum_jY_j^q$。对固定 $b<1$，若长度的 $q$ 次幂和至多 $K^b$，则上界除以 $K$ 后至多 $VK^{b-1}$，最终小于任意给定 $\epsilon>0$。区间可以重叠，也能看完圈后再选。

例如 $1.0733q=0.999950678<1$，所以任意固定 $c>0$ 下，宽度 $\lceil cK^{1.0733}\rceil$ 的区间所含日期为 $o(K)$。这里先取 $0.999950678<b<1$，再把乘法常数及舍入吸收。若 $M\le cK^{1.0733}$，单个区间就含有全部 $A\ge K$ 日，故在 H 下此类圈的 $K$ 有界。另一例是最多 $K^{0.068}$ 个宽度 $K$ 的区间，因 $q+0.068=0.99966<1$，同样只能覆盖 $o(K)$ 日。两例都未到 $M\le K^2$ 的尺度。

**`L-collatz-ridge-truncation`**　对任意有限圈族 $\mathcal F$，先从 (1) 得

$$
 \sum_{C\in\mathcal F}\min(t,\Delta_C)
 \le\sum_{x\ {\rm in}\ \mathcal F}\min(t,1/x)
 \ll t^{1-q}\qquad(t>0).
 \tag{2}
$$

第一步用 $3\ln 2>1$ 和正项截断的次可加性，再用不同圈不交。若 $0<t\le1$，令 $N=\lceil1/t\rceil$，则 $1/t\le N\le2/t$。$x\le N$ 的部分至多 $VtN^q$。在 $2^jN<x\le2^{j+1}N$ 上，以 $V(2^jN)^q$ 乘 $1/(2^jN)$ 即可。几何比 $2^{q-1}<1$。若 $t>1$，从 $N=1$ 起直接计所有倒数，得常数上界，而 $t^{1-q}\ge1$。在有限族上可一直求至最后一个非空带，避免对全部圈建索引。

每个 $\Delta_C\ge t$ 的圈至少贡献 $t$，故这样的圈数至多 $C_0 t^{-q}$。这条分布界本身不足以给 $\sum_C\Delta_C^q<\infty$，例如抽象数列 $j^{-1/q}$ 的分布符合上界，取 $q$ 次幂后得到调和级数。

## 3　无条件的幂和

**`L-collatz-ridge-moment`**　这里改用 $s=19/20$。关键是[峰高导读中的严格周期点界](https://github.com/Esythium/goldbach-proofs/blob/7c9445915fd4044de47845618328794ee011cdc7/research/proposals/collatz-recurrence/routes/peak.md)。以下给出需要的推导，便于把本题作为独立入口。

在 $[1,2^j]$ 中给每个数权重 $b^{w_j}$，其中 $b=12/7$。平移 $2^j$ 保持前 $j$ 个奇偶，且第 $j$ 个状态之差为奇数 $3^{w_j}$。归纳中第 $i$ 个状态差是 $2^{j-i}3^{w_i}$。区间长度加倍时权重和乘 $1+b$，故总权为 $(19/7)^j$。若 $2^j<4\cdot3^{w_j}$，则 $233(w_j+2)>147j$，因为 $3^{147}<2^{233}$。合格起点数至多 $4r^j$，其中

$$
 r=\frac{19/7}{(12/7)^{147/233}},\qquad 1<r<2^{19/20}.
$$

右端严格性可用如下整数比较核验。

```python
assert 3**147 < 2**233
assert 19**(233*20) < 2**(19*233) * 7**(86*20) * 12**(147*20)
```

其余起点在 $j\ge1$ 时满足 $2^j x_j\le3^{w_j}(x+2^j-1)$，因为每个奇步把 $2^ix_i$ 变为 $3(2^ix_i)+2^i$，偶步保持。于是 $x_j<2^{j-1}$。设 $P_j$ 为 $[1,2^j]$ 内全体正周期点数。由单射性 $P_j\le P_{j-1}+4r^j$，得 $P_j\ll r^j$。

将 (1) 取 $s$ 次幂，使用非负数的 $(a+b)^s\le a^s+b^s$。逐圈相加时各状态至多用一次，另计 $1$，则

$$
 \sum_{C\in\mathcal F}\Delta_C^s
 \le \sum_{x\ {\rm in}\ \mathcal F}x^{-s}
 \ll 1+\sum_{j\ge1}r^j 2^{-s(j-1)}\ll 1.
 \tag{3}
$$

这里用到的正是 $r<2^s$。若只知 $P_j\ll 2^{sj}$，末式无法收敛。与 (2) 一样，本式容许保留同钟的多只圈。


## 4　三个不同的计数对象

设 $g=\gcd(A,K)$，$(a,k)=(A/g,K/g)$，$d=a-\alpha k=\Delta/g$。例如形式上的 $(8,5)$ 和 $(16,10)$ 对应同一方向、两个时钟。若给第二个时钟再添一只圈，方向和时钟计数均不变，圈数加一。这个示例只说明重数约定，不声称这两个时钟有真实的圈。

**`L-collatz-ridge-wedge`**　任取实数 $\alpha$。若非负整数对满足 $0<k\le R$、$0<d=a-\alpha k\le t$，且方向互不相同，则共有至多 $2+2Rt$ 对。因为

$$
 |k_1d_2-k_2d_1|=|k_1 a_2-k_2 a_1|\ge1.
$$

把 $d/k\le t/R$ 的点按 $d/k$ 升序列出，间距至少 $1/R^2$，总跨度至多 $t/R$。其余点按 $k/d$ 排序，间距至少 $1/t^2$，总跨度至多 $R/t$。各得 $1+Rt$。这对可能小于 $1$ 的宽度仍有效。不同方向的条件不能丢掉。

**`L-collatz-ridge-directions`**　每个既约方向仅保留一只代表圈。限定 $k\le R$ 而允许实际 $K$ 更大。对 $d\le t$ 用上面的 $2+2Rt$，对 $d>t$ 用 $\Delta=gd>t$ 和 (3)，至多 $O(t^{-s})$ 只。取 $t=R^{-1/(1+s)}=R^{-20/39}$，得到不同方向数 $O(R^{19/39})$。上界的常数与代表的选择无关。

**`L-collatz-ridge-clocks`**　取整数 $1\le G\le B$，现在限定 $K\le B,\ g\ge G,\ d\ge G/B$。只合并相同的 $(A,K)$，每对取一只圈。对 $\Delta\ge t$ 仍由 (3) 得 $O(t^{-s})$。对 $\Delta<t$ 按实际公因数 $g$ 分组。在同组内，方向相同就意味着时钟相同。应用上面的间距论证，取 $R=B/g$ 及宽度 $t/g$，该组至多

$$
 2+2Bt/g^2
$$

个。因 $gG/B\le gd<t$，非空组的个数不超过 $tB/G$，所以每组的常数也能相加。用 $1/g^2\le2/(g(g+1))$ 得总计至多 $6Bt/G$。取 $t=(B/G)^{-20/39}$，得到不同实际时钟数 $O((B/G)^{19/39})$。这是无条件结论，保留了 $d\ge G/B$ 这个范围。下段说明其补集至多占一条方向。

**`L-collatz-ridge-exception`**　以下两题重新加入 H。仍取 $K\le B,\ g\ge G$。若两个不同方向的 $d$ 都小于 $G/B$，因为 $k\le B/G$，行列式就是两个严格介于 $0$ 和 $1$ 之间的数之差，不可能是非零整数。删除这条可能的方向即可，若没有可取 $0/1$。余下的**每只圈**都有 $\Delta\ge G^2/B$。在 (2) 取此阈值再除以阈值，得圈数 $O((B/G^2)^q)$，适用于 $G^2>B$。

**`L-collatz-ridge-multiples`**　固定任意既约方向 $a/k$，$k>0$，$d=a-\alpha k>0$。由互素性，实际对正是 $(ga,gk)$，故不同的实际对正好对应不同的 $g$。若有 $r>0$ 个这样的倍数，至少 $r/2$ 个满足 $g\ge r/2$。各取一只代表圈，对 $t=rd/2$ 应用 (2)，得

$$
 r/2\ll(rd/2)^{-q},\qquad r\ll d^{-q/(1+q)}.
$$

这里未限定 $K$ 的大小。若另限 $K\le B$，还可以和 $B/k$ 取小。若 $d$ 极小，保留这条方向仍可能代价很大。这也说明了只控制方向数离控制圈数还有多远。

## 5　单圈里的高度分布

本节起不再用 H。以下 $q$ 是正整数分母，和前文的实数指数无关。

**`L-collatz-ridge-grid`**　圈内奇输入依次编号 $j=0,\dots,K-1$，它们的真实日期为 $i_j$。于是 $w_{i_j}=j$。把整圈的既约对写作 $(a,k)$，有

$$
 h_{i_j}=h_0+\frac{a j-k i_j}{k}+\eta_j,\qquad
 \eta_j=E[0,i_j)-j\Delta/K.
$$

两个日期之间，$E$ 的增量和线性项的增量都属于 $[0,\Delta]$，所以任意两个 $\eta_j$ 相差至多 $\Delta$。若只取 $y\le h_{i_j}\le y+u$ 的点，则整数 $a j-k i_j$ 的最大值减最小值至多 $k(u+\Delta)$。每个整数只可能对应一个 $j\bmod k$，因为 $a,k$ 互素。$K=gk$，故至多有 $g$ 个日期对应同一整数。乘起来就是 $K(u+\Delta)+g$。算宽度时用同向增量差很重要，分别对两个误差取绝对值会多损失一份 $\Delta$。

**`L-collatz-ridge-arc`**　换成不超过一周的弧 $[s,e)$，以 $L$ 表示其中的奇输入数。任取互素整数 $p\ge0,q\ge1$，记 $\xi=1/q+|q\alpha-p|$。在这段弧上能得到更便于相加的局部形式

$$
 \#\{s\le i<e:x_i\ {\rm odd},\ y\le h_i\le y+u\}
 \le L(u+\xi)+q(1+E[s,e)).
 \tag{4}
$$

按时间顺序每 $q$ 个奇输入分一组，最后的不足组直接计至多 $q$。完整组内从 $j=0$ 到 $q-1$ 编号，把真实日期记为 $i_j$。从 $i_0$ 写对数恒等式可得

$$
 h_{i_j}=h_{i_0}+\frac{p j-q(i_j-i_0)}q+
 (\alpha-p/q)j+E[i_0,i_j).
$$

分子整数模 $q$ 互不相同。在带内，它们的跨度至多 $q(u+|q\alpha-p|+E_{\rm group})$，其中 $E_{\rm group}=E[i_0,i_{q-1})$。整数个数至多跨度加一，包含两个端点。完整组数不超过 $L/q$，组内修正来自互不重叠的日期，故总和不超过 $E[s,e)$。把这些相加即得 (4)。题面把最后的局部修正放宽为 $\Delta$，在多段求和时保留局部形式更合适。

例如取 $p/q=19/12$，则 $|q\alpha-p|\simeq0.01955001$。用整圈的 $A/K$ 会受公因数影响，选择自己的分母可把误差分成按长度累积的一项和按弧段个数累积的一项。

**`L-collatz-ridge-mass`**　设正整数 $m$ 不大于弧中每个奇输入。对每个这样的输入，令 $z_i=\log_2(x_i/m)\ge0$，有

$$
 \frac{m}{x_i}\le \frac12+
 \int_0^1 {\bf1}_{z_i\le u}(\ln2)2^{-u}\,du.
$$

$0\le z_i\le1$ 时取等号，否则右边等于 $1/2$。在 (4) 取 $y=\log_2m$，有限和与积分交换，使用

$$
 \int_0^1(\ln2)2^{-u}du=\tfrac12,\qquad
 \int_0^1 u(\ln2)2^{-u}du=\frac1{2\ln2}-\tfrac12
$$

得到

$$
 \sum_{\substack{s\le i<e\\ x_i\ {\rm odd}}}\frac m{x_i}
 \le b L+\tfrac q2(1+E[s,e)),\qquad
 b=\frac1{2\ln 2}+\frac{\xi}{2}.
 \tag{5}
$$

例如 $p/q=19/12$ 时 $b\simeq0.77278919$，其极限主项为 $1/(2\ln2)\simeq0.72134752$。为使 $\xi$ 任意小，考察 $0,\alpha,\dots,N\alpha$ 的小数部分，按 $N$ 等分区间抽屉得到 $1\le q\le N$ 和 $|q\alpha-p|\le1/N$。约分只会减小后者。若约分后分母有界，则某个有理数将等于 $\alpha$，这会给出 $2^p=3^q$，由唯一分解可知不可能。因而可同时使 $1/q$ 和 $|q\alpha-p|$ 足够小。确定精度后应先固定这个分母，再让圈变长。


## 6　同一峰的两侧与多次远足

以下总从最低点 $m$ 出发。对高段计数时奇日必须按输入归属，切口两侧的端点不能重复。

**`L-collatz-ridge-wings`**　取 $R\ge1$ 为整数，$0\le s<n<e\le A$，$x_n=M$。要求 $x_s,x_e\le Rm$ 且 $s<i<e$ 均有 $x_i>Rm$。记

- $L$ 为 $(s,e)$ 的奇输入数，
- $U$ 为 $[s,n)$ 的偶输入数，
- $V$ 为 $[n,e)$ 的奇输入数。

这时同时成立

$$
\begin{aligned}
 3m(\ln2)\Delta &\le b(K-L)+\tfrac q2(1+\Delta)+L/R,\\
 \log_2(M/(Rm))+U+\gamma V &\le \gamma(L+1)+\Delta.
\end{aligned}
\tag{6}
$$

第一式用 (1)。高段内部每个奇输入权至多 $1/R$。其余日期从 $e$ 走到 $A+s+1$，右端不计，正好包含入口 $s$ 的下一周副本，弧长不超过 $A$，故可用 (5)。第二式只看从 $s$ 到 $n$ 的净升，$[s,n)$ 的奇输入数至多 $L+1-V$，每个奇步上升 $\gamma$ 加实际修正，每个偶步下降 $1$。再用 $x_s\le Rm$。入口 $s$ 在第一式属于补集，在第二式作为额外可能的一次上升。

**`L-collatz-ridge-square`**　固定正整数 $c$，设 $K^2/c\le m\le cK^2$ 且 $M^{10}\ge2^K$。令 $R=K$，则对充分大的 $K$ 有 $Km<M$。选择最高点 $n$，左右各取距它最近且不超过 $Km$ 的日期 $s,e$，它们存在是因 $x_0=x_A=m$。由 (1) 的第一步及每个奇输入至少为 $m$，有 $\Delta\le K/(3m\ln2)=O_c(1/K)$。

把 (6) 第一式乘 $2\ln2$，第二式除以 $\gamma$，再相加。因 $2b\ln 2=1+\xi\ln2$，$L$ 的主项恰好抵消。借助 $\log_2 M\ge K/10$ 得

$$
 6(\ln2)^2m\Delta+\frac{K/10+U}{\gamma}+V
 \le K+(\xi\ln2)K+
 q(\ln2)(1+\Delta)+2\ln2+1+
 \frac{\Delta+\log_2(Km)}{\gamma}.
$$

对给定 $\epsilon>0$，先使 $\xi\ln2<\epsilon/2$ 并固定 $p,q$，余项为 $O_{c,q}(1+\log K)$。这给出题面上界 $(1+\epsilon)K$。特别地，在这样的无界族上，

$$
 \limsup\frac{m\Delta}{K}
 \le \frac{1-1/(10\gamma)}{6(\ln2)^2}
 \simeq 0.2875927673.
$$

此处不要求 $K\Delta$ 另有正下界。若左边沿某子列趋于这个上端，沿该子列必须 $U+V=o(K)$。这限制反向步骤的数目，仍允许它们分散在两翼。

**`L-collatz-ridge-variation`**　给定同一圈上彼此不重叠的半开区间 $I=[u,v)$，共 $r$ 个。令 $D=\sum_I (h_v-h_u)_+$。固定一个整数 $R\ge1$。若 $I$ 内有不高于 $Rm$ 的输入，取最后这样的日期 $j$，保留 $[j+1,v)$。若无此类输入，保留整个 $I$。这些保留段可以为空，共含 $N$ 个奇输入。对于前一种情况，从 $u$ 到 $j$ 净升至多 $\log_2 R$，另支付 $j$ 日可能的一次上升。其余只计保留段内的奇上升。把原区间的修正相加至多 $\Delta$，因此

$$
 D\le\gamma N+r(\log_2 R+\gamma)+\Delta.
 \tag{7}
$$

所有保留段内的奇输入权至多 $1/R$。它们的日期补集分成至多 $r+1$ 条弧，按 (5) 的局部形式估计。即使空弧也可多给一个常数项，全部局部修正加起来仍至多 $\Delta$。从而

$$
 3m(\ln2)\Delta\le b(K-N)+\tfrac q2(r+1+\Delta)+N/R.
 \tag{8}
$$

合并 (7)、(8) 得到有限版

$$
\begin{aligned}
 6(\ln2)^2m\Delta+D/\gamma\le{}&
 K+(\xi\ln2+2\ln2/R)K\\
 &+\left(q\ln2+1+\frac{\log_2 R}{\gamma}\right)r
 +q(\ln2)(1+\Delta)+\Delta/\gamma.
\end{aligned}
$$

先固定 $p,q,R$ 使第一行的额外系数不到 $\epsilon/3$。再取 $\delta>0$，使 $r\le\delta K$ 时第二行的 $r$ 项不到 $\epsilon K/3$。最后由 (1) 取统一的 $K$ 下限处理余项。这一顺序允许看完整圈后再选切口。只选从最低点到最高点的一段即得开篇公式。若每条补弧都先换成整圈的 $\Delta$，会多出 $r\Delta$，这里刻意保留了可相加的局部修正。

## 7　适用范围与接下来的问题

1. **圈数与方向数**　(3) 允许有无限多只极稀疏的圈。仅有一个随分母快速下降的漂移上界，无法阻止越来越好的有理逼近。需要利用这些时钟能否由整周整数轨道实现，或限制共用一个时钟的圈数。
2. **低处的真实聚集**　式 (5) 只统计高度带。对于 $x_i>2m$，每个奇输入至少浪费了 $1/2-m/x_i$ 的上界余量。若能在保留段之外独立保证大量这样的输入，便能改进联合界。由已选高段本身得出的余量不能再加第二次。
3. **峰形与峰高**　一个高度为 $2^{\sqrt K}$ 的假想峰，能远高于每个固定幂，同时在 (7) 中只需要次线性净升。该例只比较尺度。现有必要条件没有证明统一多项式峰高，更没有证明正周期点有限。

### 来源与独立性

[固定版本的峰高路线](https://github.com/Esythium/goldbach-proofs/blob/7c9445915fd4044de47845618328794ee011cdc7/research/proposals/collatz-recurrence/routes/peak.md)给出基本计数、调和式、平方谷检验及其未解范围。[同版总览](https://github.com/Esythium/goldbach-proofs/blob/7c9445915fd4044de47845618328794ee011cdc7/research/proposals/collatz-recurrence/README.md)说明这些目标在复现与周期点有限性中的位置。

多圈总量、例外方向和同圈净升问题沿用未发表研究稿中的思路。这里给出的双向间距证明和有限分组推导以可独立核验为目标。较精细的矩估计没有引入本页的无条件部分，H 所列数值也没有归于上述公开导读。题目的增量在于列明每项计数的对象、证明如何转移、以及同一个峰上的两个侧翼必须共同满足什么限制。本文不作数学首创、外部审稿或形式化通过的声明。

### English summary

A primitive positive cycle has least shortcut period $A$, odd count $K$, minimum $m$, maximum $M$ and drift $\Delta=A-K\log_2 3$. The strict elementary point bound yields a uniform $19/20$ moment over finite families of distinct cycles. Determinant spacing controls reduced directions and, after grouping by the common divisor, actual clocks outside one possible ray. Five implications separately assume a marked image bound with exponent $0.93166$ at times at least $12.05\log_2(2Y)$.

For a single cycle, group consecutive odd inputs using a fixed rational approximation to $\log_2 3$. Local height counts integrate to a reciprocal bound. The local logarithmic corrections add over disjoint arcs, which gives a joint bound on near-minimum mass and net ascent. In the square-minimum, exponential-peak test the same argument counts even steps before a peak and odd steps after it. These necessary conditions leave the general peak problem and finiteness of periodic points open.
