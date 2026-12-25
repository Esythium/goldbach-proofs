# 互异奇弧的低点计数与平方高度

令 $x_0,\ldots,x_{K-1}$ 为互异正奇数，$K\ge1$，每条实边满足

$$2^{a_i}x_{i+1}=3x_i+1,\qquad a_i\in\mathbb Z_{\ge1},\qquad 0\le i<K-1.$$

写 $M=\max_i x_i$，$m$ 为任意正整数下界，$E=\sum(a_i-2)_+$，$b=\#\{i:a_i\ge3\}$。不计末点的出边。下文 $\lg=\log_2$，$\alpha=\lg3$。

|想先做什么|题目|要交付的结论|
|---|---|---|
|不使用解析假设，直接攻高度界|`L-collatz-shell-power-barrier`|$K\ge2\cdot3^{511}$ 且 $M^5\le K^8$ 时，$2000E>K$ 且 $110b\lg K>K$|
|从一项有限乘积开始|`L-collatz-shell-product-drift`|把平均赋值的对数误差改成整数式|
|构造短窗的有限模型|`L-collatz-shell-strip-coupling`|给出平移矩阵并逐边控制所用质量|
|从短窗假设推到平方高度|`L-collatz-shell-bulk`、`L-collatz-shell-frequency`、`L-collatz-shell-square`|证明带明示常数的条件推论，包括不限制 $M/m$ 的次数下界|
|允许很多条弧，只看低点|`L-collatz-shell-family`|对全族只使用一次联合得分上界|

**来源与范围。** [rStation 414 v1 定理 1](https://rstation.ai/problems/collatz/papers/414/v1) 和[奇弧导读第 2 节](https://github.com/Esythium/goldbach-proofs/blob/7c9445915fd4044de47845618328794ee011cdc7/research/proposals/collatz-recurrence/routes/arc.md)给出同字回推计数的背景。[同一导读第 3 节](https://github.com/Esythium/goldbach-proofs/blob/7c9445915fd4044de47845618328794ee011cdc7/research/proposals/collatz-recurrence/routes/arc.md)列出短窗假设 W 以及两个统一估计 A、B。本页推导有限字典、显式高度界、非循环平移构造和改进的条件常数。下文的论证供形式化使用，未由出处代为证明这些增量。第 1、2 节及第 3 节的矩阵、产品和权重计算均不需要 W。只有给出得分预算的结果才使用相应前件。

## 1. 倾斜计数与缺少历史的日期

### 正整数字典

`L-collatz-shell-tilted-dictionary` 允许任意有限的长度 $n$ 正整数字集合。取 $z>0$、$u\ge0$、$zu<1$。单字母 $a$ 的权是 $z^{a-1}u^{(a-2)_+}$，$a=1,2,3,4$ 时依次为 $1,z,z^2u,z^3u^2$。取一个覆盖所有字母的整数上限 $H\ge1$，空集直接处理。用非负性放大到 $\{1,\ldots,H\}^n$，对有限乘积展开求和，得上界

$$\left(1+z\sum_{r=0}^{H-2}(zu)^r\right)^n\le\left(1+\frac z{1-zu}\right)^n.$$

$H=1$ 时几何和为空，$n=0$ 时只有空字。可先证明每个坐标的有限和，再用乘积展开，无须定义无穷字典测度。

`L-collatz-shell-reverse-packing` 取不同的正奇终点 $y<2\cdot3^n$，每点自选一条 $n$ 步逆历史。两条同字路径相减可得 $2^{\sum a_j}(y-y')=3^n(x_{\rm past}-x'_{\rm past})$，故 $2\cdot3^n\mid y-y'$，从而 $y=y'$。字典中每个字至多使用一次。令 $R=\sum a_j-\alpha n$，$E_t$ 表示所取历史的超额。取 $z=7/5,\ u=2^{-16}$，提取公共因子后得

$$\sum_y z^{R}2^{-16E_t}\le
\left[z^{1-\alpha}\left(1+\frac z{1-zu}\right)\right]^n\le1.973^n.$$

最后一步由 $3^{12}>2^{19}$ 和 $(1+z/(1-zu))^{12}<1.973^{12}z^7$ 得到。这个界允许路径相交，$n=0$ 时至多有终点 1。

### 两种删行估计

`L-collatz-shell-censored-jensen` 设 $S\subseteq I$ 为低点集，容量 $v_i\ge0$，高度 $0\le h_i\le N$，在 $S$ 外 $h_i=N$。非负矩阵 $p$ 的行列和各自不超过对应容量，$S$ 外的行和为零。记行和、列和为 $r_i,s_i$，$T=\sum_{i\in S}v_i$，$P=\sum_{ij}p_{ij}$。先证明

$$\sum_{ij}p_{ij}(h_j-h_i)=\sum_{i\in S}(r_i-s_i)(N-h_i)\ge-N(T-P).$$

这里用 $s_i\le v_i$ 和 $\sum_{i\in S}(v_i-r_i)=T-P$。令 $c,B\ge0$，实费用满足 $\sum p_{ij}D_{ij}\le B$，再记 $U=\sum p_{ij}2^{c(h_j-h_i)-D_{ij}}$。对剩余项作 Jensen，及在其上另添质量 $T-P$、指数为零的项再作 Jensen，分别给出

$$
P2^{-(B+cN(T-P))/P}\le U,\qquad
T2^{-B/T}\le U+(1+cN)(T-P).
$$

第二式用了 $1-2^{-x}\le x$（$x\ge0$）及 $2^{-B/T}\le1$。当 $P=0$ 或 $T=0$ 时，带零质量的乘积按零处理。第一式适合大量删行后仍能保住固定比例质量的场景，第二式适合仅损失边界项的场景。

### 固定长度、任意低点

`L-collatz-shell-local-entropy` 和 `L-collatz-shell-clean-entropy` 取 $n\ge1$、$1\le Y<2\cdot3^n$，$V$ 为 $x_i\le Y$ 的日期数。若存在 $j<i\le j+n$ 且 $i<K,\ x_i\le Y$，则对边 $j$ 收费。每边只计一次，所得超额、异常次数记作 $E_Y,b_Y$。例如 $7\to11\to17\to13\to5$ 的字为 $(1,1,2,3)$。取 $n=2,Y=13$ 时低点下标为 $0,1,3,4$，边 2 同时服务下标 3 和 4，边 3 贡献一次，故 $V=4,E_Y=b_Y=1$。

对 $i\ge n$ 的低点，把单位质量送到 $i-n$。取 $h_j=\min(\lg Y,\lg x_j)$。各真边有 $a_j-\alpha=\lg(x_j/x_{j+1})+\lg(1+1/(3x_j))$，因此逆读偏差至少为 $h_{i-n}-h_i$。以 $c=\lg(7/5)$ 代入上一节，每列至多收一次，每个相关边在所用窗口中至多出现 $n$ 次。

* 取费用为窗口超额的 16 倍，$B=16nE_Y$，缺失行数至多 $n$。第二式加逆历史计数给 $V2^{-16nE_Y/V}\le1.973^n+4n^2$。这里 $n(1+c\lg Y)\le n(2+2n)\le4n^2$。
* 删掉一切遇到异常的窗口，额外损失至多 $nb_Y$ 行。任选恰好 $P=(V-n-nb_Y)_+$ 个剩余日期。所有费用为零。第一式配合 $c<1/2$ 和 $\lg Y\le1+1.6n$ 得 $P2^{-(1+1.6n)(V-P)/(2P)}\le1.973^n$。$P=0$ 时结论仍成立。

## 2. 一个带显式起点的无条件高度界

`L-collatz-shell-power-barrier` 可以独立完成。沿用第 1 节的有限证明，取 $Y=M$，以及使 $M<2\cdot3^n$ 的最小非负整数 $n$。互异性给 $M\ge K$。若 $K\ge2\cdot3^{511}$ 且 $M^5\le K^8$，则 $n\ge512$ 且 $M\ge2\cdot3^{n-1}$。此时 $V=K$，每条实边均在下一个低点之前。

1. 反设 $2000E\le K$。第一个低点估计给 $K\le2^{n/125}(1.973^n+4n^2)$。对 $n=512$ 直接验 $4n^2\le0.02\cdot1.973^n$，此后因 $(513/512)^2<1.973$ 逐步保持。
2. 反设 $K^{110b}\le2^K$。写 $t=\lg K\ge800$，则 $n\le1+1.6t/\alpha\le1.02t$。由 $K=2^t\ge t^3/48$ 得 $n\le K/10000$。因此 $n+nb\le K/10000+1.02K/110<0.01K$。第二个低点估计给 $0.99K\le1.973^n 2^{(1+1.6n)/198}$。

两种反设都给出 $K\le1.02\cdot1.973^n 2^{n/120}\le1.985^n$。其中 $(1.985/1.973)^{120}>2\cdot1.02$。又有 $(1.985^8/3^5)^{256}<(2/3)^5$，故 $K^8<(2\cdot3^{n-1})^5\le M^5$，矛盾。这个较保守的起点方便全程用整数复核。高度指数 $8/5$ 距离平方仍有缺口，尤其 $1.973>\sqrt3$。


## 3. 短窗、块权与非循环平移

取 $N=\lg Y\ge10^7$，单弧全高时 $Y=M$。令

$$\ell=\lfloor N/10^7\rfloor,\quad L=\lfloor0.922N\rfloor,\quad \tau=N+6\ell,\quad c=\lg(33/25),\quad q=0.49284.$$

自日期 $i$ 起逆读，$R(i,t)=\sum_{r<t}(a_{i-1-r}-\alpha)$，$0\le t\le i$。令

$$
e_i=\min\left\{(2-\alpha)\ell,\ R(i,\ell)-\min_{0\le j\le\ell}R(i,j)\right\},
\qquad w_i=(3\alpha\ell-e_i)/4.
$$

$i<\ell$ 时直接置 $e_i=0$，这只补足日期容量。下文的合法历史从不使用补出的赋值。给每个 $i\ge L$ 选一个整数 $k\ge0$，要求 $t=k\ell\le i$ 和

$$N+4\ell\le\sum_{r<k}w_{i-r\ell}\le N+8\ell.$$

它的得分为 $2^{cR(i,t)-16E(i,t)}$，其中 $E(i,t)$ 为相应 $t$ 条实边的超额。所谓**得分预算 $Z$**，即对所指定的每个日期各选一个合法窗时，每种联合选择的得分和都 $\le Z$。没有把所有可能的选择相加。导读的 W 若成立，取每个奇点的沿弧历史就给出预算 $Z=CY^q$，互异性保证每个终点只用一次。单弧题面只用该弧上沿实边的选择。题面中的 $C$ 是给定参数。需要全族一致结论时，它也必须一致。

### 平均权重

`L-collatz-shell-product-drift` 从 $(3x+1)^3\le27x^2(x+2)$ 开始，展开后差为 $27x^2-9x-1>0$。各实边相乘得

$$
\left(\frac{2^{\sum a_i}x_{K-1}}{3^{K-1}x_0}\right)^3
\le\prod_{i<K-1}\frac{x_i+2}{x_i}\le\prod_{\substack{1\le j\le M\\ j\ {\rm odd}}}\frac{j+2}{j}=M+2.
$$

这是整数题面的有理数证明。$K=1$ 时空乘积为 1。若 $N=\lg M\ge10^7$ 且 $K>M^q$，则

$$K>M^q\ge N^3/750>10^7N,\qquad
1+\sum a_i\le \alpha K+1-\alpha+N+\tfrac13\lg(M+2)<(\alpha+0.001)K.$$

第一个不等式链只用 $q>2/5$、$\ln 2\ge1/2$、$\exp x\ge x^3/6$。补的 1 仅用于平均。

`L-collatz-shell-weight-reserve` 令 $D_*=\sum_{i<K}w_i/(\ell K)$，假设补 1 后平均赋值 $\le\alpha+0.001$。由 $2^{15849}<3^{10000}<2^{15850}$ 取 $1.5849\le\alpha\le1.5850$。按两种方式界定 $\sum e_i$。

* 每次回升不超过块内正部之和。由 $(a-\alpha)_+=(2-\alpha)(a-1)+(\alpha-1)(a-2)_+$，并且每边在至多 $\ell$ 块中出现，得 $4D_*\ge3\cdot1.5849-0.4151\cdot0.586-0.585 E/K$。
* 把所有含异常的块单列。它们至多 $\ell b$ 个，每块的回升已截到 $(2-\alpha)\ell$。其余块只计赋值 2，个数可用 $\sum(a_i-1)$ 控制。故 $4D_*\ge3\cdot1.5849-0.4151(0.586+\ell b/K)$。

|使用条件|$D_*$ 的下界|乘数 $d$|$dD_*$ 的下界|
|---|---:|---:|---:|
|$E/K\le0.01$|1.12640035|0.888|1.0002435108|
|$E/K\le0.001$|1.1277166|0.887|1.0002846242|
|$\ell b/K\le10^{-6}$|1.127862746225|0.887|1.000414255901575|

三行都使 $\tau/D_*\le dN$。中间一行是用于总超额终点的额外计算。最后一行不限制异常边的赋值大小。

### 用有限区间构造矩阵

`L-collatz-shell-strip-coupling` 只要求 $1.0849\ell\le w_i\le1.2\ell$，上述块权满足。按模 $\ell$ 分日期，每类依下标从大到小排列，令 $I_i=[A_i,A_i+w_i)$，其中 $A_i$ 是同类更大下标的权之和。对 $i\ge L$，若 $j$ 与 $i$ 同类，置

$$p_{ij}=\max(0,\min(A_i+w_i+\tau,A_j+w_j)-\max(A_i+\tau,A_j)).$$

其余项取零。这里是交长的四则运算公式。

1. 对 $i\ge L$，其后的同类区间总长至少 $1.0849\ell\lfloor i/\ell\rfloor\ge1.0849(0.922N-2\ell)>\tau$。因此整行平移像仍在这条有限线段内，行和等于 $w_i$。平移像互不相交，列和至多 $w_j$。若 $K\le L$ 则全零即可。
2. $p_{ij}>0$ 时有 $j=i-k\ell$。两区间左端之差 $A_j-A_i=\sum_{r<k}w_{i-r\ell}$ 在 $\tau\pm1.2\ell$ 内。因此属于合法权区间，且 $k\ell\le(N+8\ell)/1.0849<0.922N$。这也保证每个需选择的日期都有合法窗。
3. 固定实边 $e$，每条线段上 $i>e$ 与 $j\le e$ 之间至多一个切口。能跨过切口的平移起点只在其左邻长 $\tau$ 的区间内。逐类相加即 $\sum_{j\le e<i}p_{ij}\le\tau\ell$。同一真实边被很多窗口访问时仍适用这个上界。

## 4. 从得分预算到三个有限估计

`L-collatz-shell-transfer` 假设 $Y=M$，有下界 $0<D\le D_*$ 和预算 $Z\ge0$。每行选支集里得分最大的一项，一起代入题设。因 $w_i\le1.2\ell$，矩阵加权的得分和不超过 $1.2\ell Z$。这一步只选一次，不能把同一终点所有不同历史的得分相加。

先取 $D=D_*$。每项高度差取 $h_j-h_i=\lg(x_j/x_i)$，不超过相应逆读偏差。全容量 $T=D_*\ell K$，删去的前 $L$ 行容量至多 $1.2\ell L$，从逐边上界可用 $B=16\tau\ell E$。第 1 节第二个 Jensen 估计除以 $D_*\ell$ 得

$$
K2^{-16\tau E/(D_*K)}\le\frac{1.2}{D_*}\bigl(Z+L(1+cN)\bigr).
$$

接着删去经过任意异常边的矩阵元，额外损失至多 $\tau\ell b$。写 $Q=K-(1.2L+\tau b)/D_*$，则剩余质量除以 $D_*\ell$ 后至少是 $Q$。每项干净历史的得分至少为 $(m/M)^c$。另一方面，可在剩余矩阵上取费用零，用第一个 Jensen 估计。两种下界分别给

$$
Q\le\frac{1.2Z}{D_*}(M/m)^c,\qquad
Q>0\ \Longrightarrow\ Q2^{-cN(K-Q)/Q}\le\frac{1.2Z}{D_*}.
$$

最后一式使用函数 $p\mapsto p2^{-cN(K-p)/p}$ 在正半轴递增。把上述三式中的 $D_*$ 降为任意给定的 $D>0$ 时，左侧只会减小，右侧只会增大。第三式按删除的质量计算高度损失，保留了无极差限制时的有用信息。

### 多弧与局部收费

`L-collatz-shell-family` 令 $s$ 条弧的点在弧内外都互异，$V$ 为所有不超过 $Y$ 的点数。仅统计其后 $L$ 步内有同弧低点的实边，每边只付一次超额，合计 $E_Y$。对每条弧作上节矩阵，取直和并删去高点起始行。取低点为 $S$、$h_i=\min(N,\lg x_i)$，列容量保持有效，即使历史中间有很高的点也不受影响。以 $d_0=1.0849$ 计，总低点容量 $T\ge d_0\ell V$，未保留的低点容量至多 $1.2\ell sL$。正项对应步数至多 $L$，所用每条边均属于局部收费范围。应用第二个 Jensen 不等式，有

$$
T2^{-16\tau\ell E_Y/T}\le1.2\ell\bigl(Z+sL(1+cN)\bigr).
$$

利用 $t2^{-A/t}$ 在 $A\ge0$ 时随 $t>0$ 递增，取 $T$ 的下界，并用 $\tau/d_0\le0.922N$，即得

$$
V2^{-16\cdot0.922NE_Y/V}\le1.2\bigl(Z+sL(1+cN)\bigr).
$$

$V=0$ 时左侧取零。这里 $Z$ 须同时覆盖所有弧的联合选择。如果只有逐弧预算，就只能把相应预算相加。若 W 统一成立，取 $Z=CY^q$ 即得 $O(Y^q+s(\lg Y)^2)$，单弧时对数项可吸收。固定 $Y$ 的无限互异轨道最多有有限多个低点，可截在最后一个低点后再用此式。


## 5. 回接 A、B 与平方高度

`L-collatz-shell-bulk` 及 `L-collatz-shell-frequency` 都只要求沿弧 W 预算 $Z=CM^q$，$C>0$，$N=\lg M\ge10^7$。记 $C_*=2(C+1)$。若 $K\le M^q$，以下两条估计直接成立。否则第 3 节给平均赋值的上限，而且 $L(1+cN)\le N(1+N)\le M^q$。这里 $c<0.401$ 可用 $33^{1000}<2^{401}25^{1000}$ 核实。

**总超额。** 设 $100E\le K$。取 $d=0.887$（若 $1000E\le K$）或 $0.888$（其余情形）。将 $\tau/D_*\le dN$ 代入第 4 节第一式，得

$$K\le C_*M^{q+16dE/K}.$$

将 $d$ 统一放宽到 0.888，就给出原导读的 A。若 W 在足够大高度上有一致的 $C$，因 $K\le M$，上述估计对所有足够长的弧可用同一个 $C_*$。

**异常次数。** 若 $K-0.887Nb\le0$ 则直接成立。否则 $\ell b/K<10^{-7}/0.887<10^{-6}$，故 $\tau/D_*\le0.887N$。用干净历史的极差下界，把 $1.2L/D_*$ 吸收到右边，得

$$K-0.887Nb\le C_* M^q(M/m)^{0.401}.$$

放宽系数到 0.89 即供原导读的 B 使用。按受污染块截顶的步骤允许移除 $50E<K$，两式都没有使用平方高度假设。

### 平方高度下的 3 个结论

`L-collatz-shell-square` 直接以 W 预算为前件，并设 $M\le K^2,\ C_*<K^{1/100000}$。写 $t=\lg K$，有 $t\ge N/2\ge5\cdot10^6$，$K\ge M^{1/2}>M^q>10^7N$。

1. 若 $1984E\le K$，则 $d=0.887$。总超额估计给 $K<K^{\,0.00001+2(q+16\cdot0.887/1984)}$，右侧指数小于 1。
2. 若 $bt\le0.009K$，则取 $D=1.0849$，由 $N\le2t$ 得 $(1.2L+\tau b)/(DK)\le(1.2\cdot10^{-7}+2\cdot1.0000006\cdot0.009)/1.0849<0.017$。于是 $Q>0.983K$。因为 $0.802\cdot0.017/0.983<0.014$，第 4 节第三式的左侧至少为 $0.983K^{0.986}$，右侧至多 $C_*K^{2q}<K^{0.98569}$。这与 $t\ge5\cdot10^6$ 矛盾。此处未用 $m$。
3. 若另有 $M/m\le K^{0.035}$，反设 $bt\le0.563K$。次数估计的左侧至少 $(1-2\cdot0.887\cdot0.563)K=0.001238K$，右侧小于 $K^{0.00001+2q+0.035\cdot0.401}=K^{0.999725}$，仍有矛盾。

这样在明确的预算条件下同时得到 $1984E>K$、$b\lg K>0.009K$，窄带时又有 $b\lg K>0.563K$。若 W 只有一致但未知的常数，能推出充分大时的结论，无法据此给出可执行的有限核验范围。

## 6. 仍待证明的输入

短窗假设 W 需要同时处理任意逆历史的块权停时、终点偏差和超额罚因子。只控制固定步数的字典大小，或先丢掉 $2^{cR}$ 再计数，都不能直接提供这里使用的得分预算。原导读提及的四次矩、有限整数证书与有限赋值子空间定理仍需独立验证。可优先尝试只对沿弧窗口证明 $CM^q$，多弧题再单独核实联合选择。否定对所有历史的统一猜测时，也须检查反例能否实现为沿弧选择。

无条件估计与上述条件推论都未处理任意高峰的二值周期。对于一条非平凡二值周期，去掉回边即可给出 $E=b=0$ 的互异弧。第 2 节只排除满足相应起点和高度约束的周期，第 5 节还依赖得分预算。更高的周期、有限起点以下的核验和非周期轨道仍各有独立工作。

## English summary

The unconditional argument packs distinct odd endpoints into a tilted dictionary of reverse words. A finite Jensen estimate controls missing starts and gives both excess and frequency bounds at height $M^5\le K^8$ for $K\ge2\cdot3^{511}$. To address square height, finite strips replace cyclic translations. Each edge carries at most $\tau\ell$ mass. Conditional on the stated short-window score budget, this proves the two estimates used by the original odd-arc guide. Jensen on the mass that survives deletion also yields $b\lg K>0.009K$ without a range restriction under the square task hypotheses. The analytic score estimate itself remains unverified.
