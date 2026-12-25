# 三进四次矩与相容条件下的等待时间

如果四份独立随机历史的余项在模 $3^s$ 下满足两两等和，四个总等待时间还会怎样分布？这里研究随层数 $s$ 改变的**条件分布**。可证明的目标包括四次和的增长判据，以及增长严格大于一时必须出现的集中现象。偏置 $81/128$ 的几何分布究竟落在哪一支，仍待解决。

**阅读入口。** 初次接触时可先做半周期权、连续窗代价和卷积反演。希望直接处理完整推导的读者可从前缀矩阵、相依平移、未来纪录、扭曲判据或稀疏概率构造进入。下文按题号给出纸面证明路线。含增长率或递推假设的题只要求相应蕴含式。这里没有把纸面推导或数值试算视为已通过的形式证明。

**来源与适用范围。** [Tao 的 Syracuse 随机变量与 Fourier 方法](https://arxiv.org/abs/1909.03562)提供随机余项的背景。[轨道稀疏与临界幂](https://github.com/Esythium/goldbach-proofs/blob/7c9445915fd4044de47845618328794ee011cdc7/research/proposals/collatz-recurrence/routes/escape.md)给出整数窗口问题的另一条入口。下面的相容钟差判据、抽象矩阵不等式和稀疏例子按本文推导使用。不能将它们归给上述背景文献。随机等待模型可在固定奇数步数的标签计数中提供矩估计，模型的独立性不自动适用于某条确定的整数轨道。

## 模型与一层验算

令 $G_i$ 是独立同分布的正整数等待，$S_j=\sum_{i=1}^j G_i$ 是累计等待，简称钟。记 $e(y)=\exp(2\pi i y)$，分母中的 2 按模逆解释。定义

$$
Z_r=\sum_{i=1}^r3^{i-1}2^{-S_i}\pmod{3^r},\qquad
F_r(t,\theta)=\mathbf E\,e(tZ_r/3^r+\theta S_r).
$$

对模 $3^r$ 的全部频率求和，记 $C_r=\sum_t |F_r(t,0)|^4$，$D_r=\sum_t|F_r(t,0)|^2$。正层 $r$ 另记 $T_r(\theta)=\sum_{3\nmid t}|F_r(t,\theta)|^4$。最后一次等待独立，故 $F_r(3t,\theta)=\phi(\theta)F_{r-1}(t,\theta)$，其中 $\phi(\theta)=\mathbf E\,e(\theta G_1)$。于是 $A_r=C_r-C_{r-1}=T_r(0)$。零层约定 $A_0=C_0=D_0=T_0=1$。

若 $\Pr(G=k)=p(1-p)^{k-1}$，$k\ge1$，则 $Z_1=(-1)^G\bmod3$，负号的概率 $u=1/(2-p)$。两个非零频率的平方模都为 $w=1-3u(1-u)$。因此

$$
D_1=1+2w,\qquad C_1=1+2w^2,\qquad A_1=2w^2.
$$

例如 $p=81/128$ 时 $u=128/175$，$w=12577/30625$。长度 2 的平方模表为 $(w,w)$，下文的自相关权正好是 $(2w^2,0)$。一层就能查出遗漏零频或多除一次周期长度的错误。

## 保留前缀与平移信息

### 前缀矩阵

`L-collatz-moment-prefix-block` 对任意非负权和标签 $z_j\bmod n$，将

$$
B(t,k)=\sum_j p_j e(tz_j/n)u_{jk} f(\pi_j k)
$$

的 $2q$ 次绝对幂展开成两组各 $q$ 个有序前缀。对 $t$ 求和，正交只留下左右标签和相等的组，每组获得因子 $n$。取模去掉 $|u_{jk}|\le1$ 的因子，再用 $2q$ 项算术几何平均不等式。对 $k$ 求和后，每个置换都给相同的 $\sum_k|f(k)|^{2q}$。剩余权恰为只变换标签得到的 $c(t)=\sum_j p_j e(tz_j/n)$ 的 $2q$ 次绝对和。若尾表为空，原不等式两边都为零。

用于随机模型时，分割前 $s$ 次和后 $h$ 次等待。前段按完整模数计算，记为 $Z_s^{\rm pre}$。独立尾段给出

$$
Z_{s+h}=Z_s^{\rm pre}+3^s2^{-S_s} Z_h'\pmod {3^{s+h}}.
$$

写频率为 $k+3^ht$。此时 $n=3^s$，$z_j$ 是前段余项的低 $s$ 位，尾频率按 $k\mapsto 2^{-S_s}k$ 置换，前段其余信息进入相位。对固定尺度，所需余项和倍率只取有限种值。即使等待无限支撑，也可分组后把每组带扭曲的前缀相位取条件均值，模长至多 1。全表取 $q=1,2$，或只取 $3\nmid k$ 且 $q=2$，分别得到

$$
D_{s+h}\le D_sD_h,\qquad C_{s+h}\le C_sC_h,\qquad
T_{s+h}(\theta)\le C_sT_h(\theta).
$$

这是前缀到尾表的转移矩阵所给的偶次矩估计。全圆绝对三次矩涉及另一张从 $\ell^2$ 到 $\ell^3$ 的矩阵，不能套入上述偶次展开。由 $\log C_r$ 次可加和 $C_r\ge1$，得到 $\lambda=\lim C_r^{1/r}=\inf_{r\ge1}C_r^{1/r}\ge1$，并且 $C_r\ge\lambda^r$。题面常用 $L$ 表示 $\lambda$。

### 四路等和与差的字符

`L-collatz-moment-mixed-character` 取四份独立历史，在

$$
E_s=\{Z_s^{(1)}+Z_s^{(2)}=Z_s^{(3)}+Z_s^{(4)}\pmod {3^s}\}
$$

下考察 $S_s^{(1)}-S_s^{(3)}$ 的条件律 $P_s$。把余项和钟按两个模数聚合为表 $p$。对平方模各用一个正字符和一个负字符，先对余项频率求和。等和筛选有因子 $3^s$，钟的扭曲留在第一、第三路。因而

$$
H_s(\theta)=\sum_t|F_s(t,\theta)|^2 |F_s(t,0)|^2
 =3^s\,\mathbf E[\mathbf1_{E_s} e(\theta(S_s^{(1)}-S_s^{(3)}))].
$$

零扭曲给 $C_s=3^s\Pr(E_s)$。条件系数 $K_s(\theta)=H_s(\theta)/C_s=\widehat P_s(\theta)$ 属于实区间 $[0,1]$，下界来自混合平方模，上界来自四路展开。下文一般三钟字符只控制模长，不要求实非负。

`L-collatz-moment-paired-shifts` 处理一个普通的循环表。将四张平移表按第 1、3 路及第 2、4 路配对，用 $2xy\le x^2+y^2$。逐项平移求和指标后只剩两种差值的自相关。两种差的加权分布相同，故可合并。对平方表 $w=v^2$ 采用正号变换，周期为 $m$，令

$$
\nu_k=\frac1m\left|\sum_i w_i e(ik/m)\right|^2 .
$$

展开平方并求和验证 $\sum_i w_i w_{i+r}=\sum_k\nu_k\cos(2\pi kr/m)$。按差值分布平均即得题面上界。等和条件在同时交换前两路、后两路时不变，所以条件律满足所需的边缘对称性。没有使用条件下的独立性。

`L-collatz-moment-folded-weight` 是把循环表转到三进网格的配套题。模 $3^h$ 的单位群可用 $2^i$ 遍历，周期 $m=2\cdot3^{h-1}$。从 $4-1=3$ 起，若 $j\ge1$ 且 $3\nmid u$，立方使 $1+3^ju$ 与 1 的差的三进赋值恰增 1，由此得 $v_3(4^{3^j}-1)=j+1$，故 2 的阶恰为 $m$。半圈为 $-1$，因为平方为 1 的模三幂单位只有 $\pm1$。实概率的频率取负时变换共轭，$w_i=|F_h(2^i,0)|^2$ 于是具有半周期。将 $i$ 平移 $m/2$ 消去奇频，用正交及三角不等式得到

$$
\sum_k\nu_k=A_h,\qquad \max_k\nu_k\le D_h^2/m .
$$

若有额外输入 $D_h\le M d^h$，$d<\sqrt3$，可取 $\sigma=d^2/3<1$，$B=3M^2/2$。把每个偶频 $k$ 放在网格 $i/3^h$ 的 $i=3k/2$ 处，余处补零，记新权为 $W_h$。前缀展开先对低位求和筛出 $E_s$，再对四个尾因子取模并使用上面的平移估计，得到

$$
A_{s+h}\le C_s\sum_{i<3^h} W_h(i) K_s(i/3^h),\qquad
0\le W_h(i)\le B\sigma^h. \tag{1}
$$

第一式不依赖二次和的增长输入。第二式才用到它。

## 两种日期平均

### 增长为一时的正向推导

固定一个模数和任意三路，取一个非平凡联合字符，缺席的一路参数为零。令 $U_s$ 是该复字符在 $E_s$ 条件下的均值，$v_s=|U_s|$。把 $C_sU_s$ 的四路展开按余项频率分成两组。三的倍数贡献 $C_{s-1}U_{s-1}\prod_i\phi(\theta_i)$，另一组按 Hölder 估计。未扭曲的一路给 $A_s^{1/4}$，其余每路给至多 $C_s^{1/4}$，因为全频扭曲四次和展开后可用相位模长为一来界。若等待支撑差的最大公约数为 1，则任一非平凡有理字符在该支撑上非常值，故 $a=\prod_i|\phi(\theta_i)|<1$。除以 $C_s$ 后取模，再用单调性得

$$
v_s\le av_{s-1}+(A_s/C_s)^{1/4}.
$$

`L-collatz-moment-window-cost` 用 $1-y\le-\log y$ 求得

$$
\sum_{s=u+1}^{u+N} A_s/C_s\le\log(C_{u+N}/C_u)\le\log C_N .
$$

对四次根之和用两次 Cauchy，求和移项使边界至多为 $a$，于是 $(1-a)\sum v_s\le a+(N^3\log C_N)^{1/4}$。$N=0$ 时直接成立。

`L-collatz-moment-triple-mixing` 令 $\log C_N/N\to0$。上界除以 $N$ 后对任意 $u$ 一致趋零。三维 Fourier 反演去掉零字符，总变差不超过所有非零字符模长之和的一半。固定模数只有有限个字符，故可统一选取窗长。投影到任意两钟之差不会增加总变差，得到每个固定三幂模数上 $P_s$ 的前 $N$ 日平均等分。该论证没有给逐日等分，也没有让模数随 $N$ 增长。

### 增长大于一时的反向推导

`L-collatz-moment-future-records` 取 $1<a<\lambda$，令 $b_s=\log C_s-s\log a$，$e_s=\min_{r\ge s}b_r$。由于 $b_s\ge s\log(\lambda/a)$，每个尾部最小值在有限位置取得。$e_s$ 非降且 $e_0=0$。当 $e_{s+1}>e_s$ 时 $e_s=b_s$，所以对一切 $h\ge0$ 有 $C_{s+h}\ge C_sa^h$。每个正增量至多 $b_{s+1}-b_s\le\log(C_1/a)$。由 $e_N\ge N\log(\lambda/a)$，前 $N$ 个日期中合格日期比例至少为

$$
\delta=\frac{\log(\lambda/a)}{\log(C_1/a)}.
$$

当 $C_n=\lambda^n$ 时每个日期都合格，比例界等于 1。此处从 0 起计，改为从 1 起计对下自然密度没有影响。

`L-collatz-moment-convolution` 设 $p$ 为模 $n$ 的概率，$K=\widehat p\ge0$。展开 $K^b$，对每个有序样本组作字符正交，得 $\sum K^b=n p^{*b}(0)$。对非负权 $W$ 用加权 Jensen，零总权单独处理。若 $W\le M$，则

$$
\Big(\sum WK\Big)^b\le\Big(\sum W\Big)^{b-1}\sum WK^b
 \le\Big(\sum W\Big)^{b-1} M n p^{*b}(0).
$$

独立抽样的单位为整个条件差律 $p$。权重替换用到 $K^b\ge0$，特别在奇数 $b$ 时须保留这一点。

`L-collatz-moment-dense-dates` 给定正整数 $b$ 和 $1<r<\lambda/\sigma$，先选 $a<\lambda$ 近于 $\lambda$，再选 $0<t<\log a/\log\lambda$ 近于 1，使

$$
a^b\lambda^{1-b}\sigma^{-t}>r.
$$

上式可行，因为让 $a$ 递增到 $\lambda$，同时从下方逼近允许的 $t$ 上界，左边趋于 $\lambda/\sigma$。固定上述纪录日期集，令 $l=\lfloor th\rfloor$。对其中每个 $s$ 都有

$$
\sum_{j=l+1}^{h} A_{s+j}/C_s
=\frac{C_{s+h}-C_{s+l}}{C_s}\ge a^h-C_l\ge a^h/2
$$

对所有充分大 $h$ 成立，最后一步的起始层与 $s$ 无关。用式 (1) 并把第 $j$ 层的频点 $k$ 放到第 $h$ 层的 $3^{h-j}k$ 处。旧字符值不变，每个格点在每层至多出现一次。因此合并权总量至多 $C_h$，单点权至多 $B\sigma^{l+1}/(1-\sigma)$。由加权凸性，

$$
\sum_{i<3^h} K_s(i/3^h)^b
\ge (a^h/2)^b C_h^{1-b}(1-\sigma)B^{-1}\sigma^{-(l+1)}
\ge r^h
$$

对所有充分大 $h$ 同时成立。最后一步由取对数除以 $h$ 后的严格余量保证。对真实条件律反演，$P_s^{*b}(0\bmod3^h)\ge(r/3)^h$。当 $\sigma=d^2/3$ 时，这给出每个 $\xi>2\log_3 d-\log_3\lambda$ 对应的 $3^{-\xi h}$ 下界。只需取 $r>\max(1,3^{1-\xi})$ 且 $r<\lambda/\sigma$。日期集可随 $b,\xi$ 改变，选定后对所有高层有效。

取 $b=1$，在起始层之后固定一个正层，零点质量比均匀值至少多 $(r^h-1)/3^h$。正密度日期上的这个固定偏差与前 $N$ 日平均总变差趋零矛盾。故在上述独立等待、支撑差和二次和假设下，平均等分也足以推出 $\lambda=1$。

## 单个 Abel 极限能告诉我们什么

对 $0<x<\rho=1/\lambda$，令 $C(x)=\sum_{s\ge0}C_s x^s$，对 $A,H,T$ 同样记生成函数。由增长率和根值判别法，这些级数在所需范围收敛。$H_s,T_s\le C_s$ 可用四路展开得到。在只给出扭曲窗口界的题目中，改用有限首项加移位的 $C(x)$ 控制 $T(x)$。因 $C_s\ge\lambda^s$，$C(x)\ge1/(1-\lambda x)$ 在端点发散。记

$$
\Pi_x=\frac{\sum_{s\ge0} x^s C_s P_s}{C(x)} .
$$

各固定模数上的概率单纯形紧，依次取子列再对角化可得到各三幂模数同时收敛的极限 $\Pi$。若每个固定模数 $3^h$ 上的投影都均匀，就称它为 Haar 极限。

`L-collatz-moment-abel-transfer` 固定 $h\ge1$，将式 (1) 乘 $x^{s+h}$ 后求和。由于 $A(x)=(1-x)C(x)$，左端是 $(1-x)C(x)-\sum_{j<h}A_jx^j$。除以 $C(x)$，有限多项式趋零。沿同一子列取极限并除以 $\rho^h$ 得

$$
\sum_{i<3^h} W_h(i)\widehat\Pi(i/3^h)
\ge (1-\rho)\lambda^h . \tag{2}
$$

只需该层有限个系数的共同极限。抽象题允许 $C_0$ 任意符合下界的值，此时差分的零项取 $A_0=C_0$。

`L-collatz-moment-abel-haar` 对非零字符，先按三的倍数分离旧频率，原始频率按 Cauchy 估计。令 $a=|\phi(\theta)|^2<1$，有

$$
H_s\le aH_{s-1}+\sqrt{A_sT_s(\theta)}
 \le aH_{s-1}+\sqrt{A_s C_s}.
$$

将零项按 $H_0\le C_0$ 纳入 Cauchy，得 $H(x)/C(x)\le\sqrt{1-x}/(1-ax)$。当 $\lambda=1$ 时每个固定非零字符都趋零。反过来，若 $\lambda>1$ 而某一端点序列上各非零字符都趋零，式 (2) 左端只剩 $W_h(0)\le B\sigma^h$，高层矛盾。故存在一个 Haar 子列极限已足够，成立后所有极限均为 Haar。

`L-collatz-moment-twisted-test` 进一步保留 $T$。取 $l,h\ge1$，固定频率，记 $q=|\phi(\theta)|^2$。由递推和正项 Cauchy，

$$
\frac{H(x)}{C(x)}\le\min\left(1,
\frac{\sqrt{(1-x)T(x)/C(x)}}{1-xq}\right),\qquad
\frac{T(x)}{C(x)}\le \frac{\sum_{j<l}T_jx^j}{C(x)}+x^l T_l .
$$

把两个上界代入原始层的移位求和式后再令 $x\uparrow\rho$。若 $\rho<1$，分母一律为正，因此令 $D=1-\rho$ 得

$$
D\le \rho^h\sum_k W_k\min\left(1,\frac{\sqrt{D\rho^l T_l(k)}}{1-\rho q_k}\right).
$$

无需假设 $H(x)/C(x)$ 本身收敛。这给出逐窗口检验建议增长率的必要条件。要用它报出具体数值上界，还须另验全部权重、扭曲频率与误差。

`L-collatz-moment-large-spectrum` 设 $c=1-\rho>0$，固定 $0<z<1$。在式 (2) 中，$\widehat\Pi<z^h$ 的全部项合计至多 $z^h C_h=o(\lambda^h)$，所以高层至少有

$$
\frac{c}{2B}(\lambda/\sigma)^h
$$

个格点达到阈值。对任意实数 $p\ge1$ 及 $1<r<\lambda/\sigma$，选 $z$ 近于 1 使 $z^p\lambda/\sigma>r$，则各高层的 $p$ 次和至少为 $r^h$。整数次可再作卷积反演。这里对**同一个极限**成立，每个固定次数的起始层可不同。系数不可求和随之成立，反向推论不成立。上述下界没有说明极限一定有原子、一定奇异，或其系数一定不趋零。

### 为何不可求和还不够

`L-collatz-moment-sparse-law` 给出一个相容概率族。零层在唯一余类取质量 1。从第 $h-1$ 层到第 $h$ 层，先将每个质量在三个提升上均分。若 $h$ 是正平方数，再逐点乘以 $1+\cos(2\pi x/3^h)$。因各提升的余弦之和为零，旧余类的总质量保持不变，且每项非负。

普通层的 Fourier 系数只在 $3k$ 保留旧值。平方层在 $3k$ 保留旧值，在 $3k\pm1$ 各给旧值的一半。这里新旧频率分别按各自的周期取模，包括 $k=0$ 时的 $-1$。三组频率互不相交，只有零频系数为 1。于是每到一个平方层，支持数乘 3，达到 $1/2$ 的个数增加 2。层 $h$ 的两项计数依次是 $3^{\lfloor\sqrt h\rfloor}$ 和 $1+2\lfloor\sqrt h\rfloor$。例如第 4 层有 9 个非零项，5 个达到半值。任一固定有限 $p\ge1$ 的系数绝对 $p$ 次和发散，非零项却只有次指数多个。这个例子解释了为何强计数需要式 (2) 和单项上界，不涉及某一几何等待律的判定。

## 继续研究时的验收点

1. 在具体偏置上单独证明 $D_h\ll d^h$ 且 $d<\sqrt3$。由次乘性，给出某个固定 $j$ 的严谨上界 $D_j<d^j$ 即可，余数层吸收进常数。单独的浮点近似无法替代该不等式。
2. 对 $p=81/128$，可尝试在每一固定模数上证明条件钟差的平均等分，或构造一个所有有限投影都均匀的 Abel 极限。反向若能严格证明某个固定投影的前段平均偏差不趋零，也能判到另一支。只验若干有限层无法决定分支。
3. 若要应用到整数区间，仍须给出标签权与独立等待概率的比较，以及从矩估计到区间计数的推导。这里没有推出所有轨道重复或每个正整数最终命中 1。

## English summary

The even-moment prefix estimate gives submultiplicativity. Pairing the tail shifts preserves the conditional clock difference instead of imposing independence after a four-path congruence. Under an aperiodicity assumption and a second-moment rate below $\sqrt3$, unit fourth-moment growth is equivalent to averaged clock mixing and to the existence of a uniform Abel limit. Superunit growth forces concentration at all sufficiently high levels on one positive-density set of dates for each fixed power and slack. Every single Abel limit in that branch also has exponentially many coefficients above each exponentially decaying threshold. Divergence of all finite power sums alone is weaker, as the square-level probability construction shows. The geometric bias $81/128$ remains undecided.
