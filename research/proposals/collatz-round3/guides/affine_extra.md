# 首次进入一个目标集的整表估计

[全辑索引](../README.md)

本页列出数学题面和研究提示。折叠的 Lean 部分是需要证明的命题类型。条件定理只证明显式前提下的结论。

- [移动目标集的首入记录在短窗整格上的联合分布](#affine-entry-table)　数学推导

同时追踪多个目标时，一个起点可能访问其中若干个。为使每个起点最多贡献一次，先记它首次进入目标集时的落点，再记到达日期和此前的奇输入数。整格计数时三个数都要相同，最后才按两个余类汇总。举例说，目标集为 $\{1,2\}$ 时，3 的首入记录是 $(2,4,2)$，4 的记录是 $(2,1,0)$。模 1 时两者的表项相同，但把 3 和 4 合成一格就不能计入。

标量仿射拟合只估计一个固定目标的访问人数。这里允许目标集、模数、观察窗口与尺度一起变化。证明用二倍伸缩和三倍伸缩把标签分别平移，然后对所有落点和余类共用一次旋转估计。

整表误差以全部起点为尺度。即使模数为 1，同一格内的首入时间与奇输入数也必须逐项相等。文末说明何时能由绝对误差得到相对误差。

## affine-entry-table

**移动目标集的首入记录在短窗整格上的联合分布**　数学推导　[L-collatz-affine-entry-table](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-affine-entry-table)

快捷 T 将正偶数减半，奇数 n 变为 (3n+1)/2。取正整数 X,t,m,l 且 2t≤X，任取 S⊆{1,…,t}。每个正起点首次进入 S 时记录 (v,u,w)，依次是落点、步数、此前奇输入数，允许零步，未进入者没有记录。Fᵥ 数 [1,2X] 中落点为 v 的起点。取非负整数 a,k 使 a+kl≤2X，把 (a,a+kl] 等分为 k 格，每格 l 个整数。若一格内所有起点都有完全相同的记录，才按 (v,u mod m,w mod m) 将该格计一次。记各项格数为 Gᵥᵣₛ。写 z=ln(X/t)。证明存在绝对常数 C&gt;0，使所有上述数据满足 ∑|lGᵥᵣₛ−klFᵥ/(2Xm²)|≤CX[(m¹¹/z)^(1/9)+(1+ln l)³/√z]，求和遍历 v∈S 和 0≤r,s&lt;m。

<details><summary>English statement and starting points</summary>

Let T halve even n and send odd n to (3n+1)/2. For integers X,t,m,l&gt;0 with 2t≤X take S⊆{1,…,t}. Each positive start first hitting S records (v,u,w), its landing point, step count and count of prior odd inputs, including time zero. Nonvisitors have no record. Let Fᵥ count starts in [1,2X] first hitting S at v. For integers a,k≥0 with a+kl≤2X split (a,a+kl] into k cells of l integers. Count cells whose starts all have one identical record by (v,u mod m,w mod m), giving Gᵥᵣₛ. With z=ln(X/t), prove ∑|lGᵥᵣₛ−klFᵥ/(2Xm²)|≤CX[(m¹¹/z)^(1/9)+(1+ln l)³/√z] for an absolute C&gt;0, summing over v∈S and 0≤r,s&lt;m.

Encode each first entry by a unit vector indexed by the landing point and two residues, using zero for no visit. Strong synchronization of neighbors gives two different coordinate shifts under dilation by two and three. Build a periodic profile from m pieces on the logarithmic axis and track the cost of m rotations. Test the whole table against arbitrary signs, then account for cells whose exact records differ. The constant must be independent of the size of S. This allows a choice of landing points and residue classes after seeing the data in a short window, without guaranteeing relative precision for rare landings.

</details>

**如何着手**　先把首入记录按两项余类编码为单位向量，未进入者记零。相邻起点的强同步给出二倍与三倍伸缩时两种不同的坐标平移。可在对数轴上用 m 段拼出周期函数，检查走 m 次旋转以后累计多少误差。要区分一个目标的访客和整个目标集的首次落点，避免让同一起点重复贡献。用任意符号同时测试全表，再处理原始记录不一致的格子。须给不依赖目标集大小的一个常数。该界允许在短窗上后选一批首入点及余类，误差仍以整个窗口为尺度，不承诺稀少落点的相对精度。

**纸面推导**

证明用三个已公开的结果。下文 $\lg=\log_2$，$\alpha=\lg3$，隐常数均为绝对常数。

1. [BasinLog.log_ratio_separation](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/5a1ea434af7effc2211a4ba40ea5d9be41ca6262/lean/Conjectures/Collatz/BasinAffineFit.lean#L717) 给出 $|q\alpha-p|q^{9/2}\ge c>0$，对所有正整数 $q$ 和整数 $p$ 成立。
2. 在此分离条件下，[GridRotationModulus](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/5a1ea434af7effc2211a4ba40ea5d9be41ca6262/lean/Conjectures/Collatz/GridRotationModulus.lean) 断言，若周期 1 的实函数 $H$ 满足 $|H(x)-H(y)|\le |x-y|$，且 $H(x+\alpha)-H(x)$ 在任何单位区间的总变差不超过 $0<d\le1$，则 $H$ 的振幅至多 $C d^{2/9}$。当 $d>1$ 时由周期和利普希茨界可用同样的估计。
3. [AnchorFusion.cubic_bound](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/05188fde2b8b58a28586ae8ee7c94ed7e1f78602/lean/Conjectures/Collatz/BasinAnchor/Cubic.lean#L57) 给出如下计数。若从 $n$ 起的 $b$ 个连续起点，走 $h$ 步后末值或这 $h$ 步的奇输入数不全相同，称 $n$ 处失败。对正整数 $h,b$，在 $[0,2^h)$ 内失败数为 $O(2^h(1+\ln b)^3/\sqrt h)$。失败与否按 $2^h$ 周期重复。因为每个起点加上 $2^h$ 后这 $h$ 步的奇偶不变，末值增加 $3^w$，其中 $w$ 是原奇输入数。若这些 $w$ 不全相同，则平移前后都失败。若全同，则所有末值增加相同量。因此任一长 $Y\ge2^h$ 的整数区间内，失败数为 $O(Y(1+\ln b)^3/\sqrt h)$。

**从放大到坐标平移。** 记
$$
 \delta=z^{-1/2},\quad \rho=(m^{11}/z)^{1/9}=m(m\delta)^{2/9},\quad U_0=\sqrt{Xt}.
$$
两张非负表的总和各不超过 $kl\le2X$，故只须处理 $z\ge8$。取 $h=\lfloor\lg(X/t)/4\rfloor$，有 $h\asymp z$，且 $t2^h\le X e^{-3z/4}<U_0$。大于 $t2^h$ 的起点前 $h$ 步连同首尾均不进入 $S$，因为 $n\le2^jT^j n$。在此范围内，一段连续起点若不失败，所有起点要么都无记录，要么原始三元记录完全一致。

在 $S\times(\mathbb Z/m\mathbb Z)^2$ 上取实向量，以 $\|\cdot\|_1$ 度量。令 $f(x)$ 对实数 $x\ge0$ 取整数 $\lfloor x\rfloor+1$ 的记录对应的单位向量，后两坐标先取模，无记录则取零。令 $P,Q$ 分别将基向量的下标 $(v,r,s)$ 移到 $(v,r+1,s)$ 和 $(v,r,s-1)$。两者交换，$m$ 次方均为恒等。对所有 $U\ge U_0$，
$$
 \int_U^{2U}\big(\|f(2x)-P f(x)\|_1+\|f(3x)-Q f(x)\|_1\big)\,dx\ll U\delta. \tag{1}
$$
事实上在 $n-1\le x<n$ 上，二倍点对应 $2n-1,2n$，三倍点对应 $3n-2,3n-1,3n$。只需排除第一对或第二组三个连续起点失败的行。由上面的计数，至多 $O(U\delta)$ 行，每行积分至多 4。其余行中，$T(2n)=n$ 说明首达步数加一，奇重不变。$2n-1$ 的记录与 $2n$ 一样，又因 $T(2n-1)=3n-1$，删掉这一步后步数复原而奇重减一。无记录情形同样传递。这证明了 (1)。

**拼成长度为 $m$ 的周期。** 先定义 $\phi(u)=f(X2^u)$，$0\le u<1$。按 $\phi(u+j)=P^j\phi(u)$ 延拓到全实轴，$j$ 为整数。所得函数以 $m$ 为周期。我们有
$$
 \int_0^1\|\phi(u+\alpha)-Q\phi(u)\|_1\,du\ll\delta. \tag{2}
$$
写 $x=X2^u$。从 $Qf(x)$ 到 $f(3x)$ 的误差由 (1) 控制，因 $du=dx/(x\ln2)$。令 $j=\lfloor u+\alpha\rfloor\in\{1,2\}$，从 $f(3x)$ 到 $P^j f(3x/2^j)$ 至多用两次 (1) 中的二倍比较。在第 $i$ 次，$1\le i\le j$，自变量 $3x/2^i$ 落在 $[X,4X]$，可用 $U=X,2X$ 两段，且积分权是该变量的对数微分。末项恰是 $\phi(u+\alpha)$。

由 $P,Q$ 交换，(2) 的被积函数以 1 为周期。令 $\mu=m^{-1}\int_0^m\phi$，则 $P\mu=\mu$，$\|Q\mu-\mu\|_1\ll\delta$。设 $\Pi=m^{-2}\sum_{i,j=0}^{m-1} P^i Q^j$，它保留每个落点的总量并把它均摊到两项余类上。令 $\nu=\Pi\mu$。逐次比较 $Q^j\mu$ 给
$$
 \|\mu-\nu\|_1\ll m\delta \ll \rho .
$$
连续走 $m$ 次 $\alpha$ 平移，再用 $Q^m=1$，由 (2) 和三角不等式得到
$$
 \int_0^1\|\phi(mu+m\alpha)-\phi(mu)\|_1\,du\ll m\delta . \tag{3}
$$
每一步误差在长 $m$ 的区间取平均，故只付 $O(\delta)$。

**一次处理整张表。** 任取一张系数表 $\sigma$，各项绝对值至多 1，设
$$
 H(v)=\tfrac12\int_0^v \langle\sigma,\phi(mu)-\mu\rangle\,du.
$$
由均值定义它以 1 为周期，由 $\|\phi\|_1,\|\mu\|_1\le1$ 它是 1 利普希茨的。在任一单位区间上，$H(v+\alpha)-H(v)$ 的总变差至多为 (3) 左边的一半，因为其相邻增量就是相应差函数在各小区间的积分再乘 $1/2$。旋转振幅界给出 $\operatorname{osc}H\ll(m\delta)^{2/9}$。换回原来的变量，对每个区间 $J\subseteq[0,1]$，
$$
 \left|\left\langle\sigma,\int_J(\phi(u)-\mu)\,du\right\rangle\right|
 \le 2m\,\operatorname{osc}H\ll\rho .
$$
取向量各项的符号作 $\sigma$，可得积分向量的 1 范数上界，再用 $\nu$ 代替 $\mu$ 仍是 $O(\rho)$。这里没有乘以 $|S|m^2$。

**恢复自然计数。** 对任意 $I\subseteq[X,2X]$ 的子区间，用 $x=X2^u$ 换元，权函数为 $(\ln2)X2^u$。它的最大值和总变差均为 $O(X)$。对刚得到的区间积分作分部积分，得
$$
 \left\|\int_I(f(x)-\nu)\,dx\right\|_1\ll X\rho .
$$
令 $D(U)$ 为 $[U,2U]$ 上任意子区间的该范数除以 $U$ 的上确界。由 (1) 及 $P\nu=\nu$，比较 $I$ 和 $2I$ 给出 $D(U)\le D(2U)+C_0\delta$，$U\ge U_0$。故 $D(X/2^j)\ll\rho+j\delta$，只要 $X/2^j\ge U_0$。将任意 $I\subseteq[0,2X]$ 按这些二进区间分段，误差总和
$$
 \ll X\sum_{j\ge0}2^{-j}(\rho+j\delta)+U_0\ll X\rho ,
$$
其中最底部未覆盖的长度小于 $2U_0$，且 $U_0/X=e^{-z/2}$。

取 $I=[0,2X]$ 后对均值施加 $\Pi$。由于 $\Pi\nu=\nu$，且 $\Pi$ 不增大 1 范数，可把 $\nu$ 换为
$$
 \nu_*=\Pi\left((2X)^{-1}\int_0^{2X}f(x)\,dx\right),\qquad
 (\nu_*)_{vrs}=F_v/(2Xm^2),
$$
代价在均值上为 $O(\rho)$。再取 $I=[a,a+kl]$，其积分逐个计入 $(a,a+kl]$ 内的起点，得这些起点的余类表与 $kl\nu_*$ 的 1 范数距离至多 $O(X\rho)$。

**从逐点记录到整格记录。** 若 $k=0$ 即得结论。其余情形中，一格原始记录完全相同或全无记录时，两种计数相同。否则换成整格计数的损失至多为 $l$。首格以及含有不超过 $t2^h$ 的数的格，总长至多 $t2^h+2l$。对剩下每一格，若原始记录不一致，从前一格中任何一个整数起走长度 $2l$ 的连续起点段都覆盖该格，必在 $h$ 步强同步检验中失败。理由是若整段强同步，所覆盖的这一格也同步，而这一格内无人能在前 $h$ 步进入 $S$。不同格所用的前一格互不重叠，因此其损失之和由 $[1,2X]$ 内长度 $2l$ 的失败数控制，至多
$$
 C_1 X(1+\ln l)^3/\sqrt z .
$$
又 $t2^h\le Xe^{-3z/4}$。当 $l\le\sqrt X$ 时 $l/X\le e^{-z/2}$，否则 $\ln l\ge z/2$ 且 $l\le2X$。两种情形都能吸收首格和低处的损失。合并以上各项即得所求。

### 固定目标、固定模数的较弱前提推论

快捷 T 偶数减半、奇数 n 取 (3n+1)/2。假设每给 η>0 可固定非负步数 h，使所有充分大 Y 中，1≤n≤Y 的相邻对 n,n+1 在第 h 步末值或此前奇输入数不同的计数至多 ηY。记 F 为 [1,X] 中访问正整数 t 的起点数，A 为其中首达步数和此前奇输入数模 m 分别为 r,s 的个数，允许零步。证明每给正整数 m 和 ε>0，有自然数 K 使所有 t>0、X≥Kt 和非负整数 r,s 均有 |m²A−F|≤εX。

把 $A(t,X,m,r,s)/X$ 记为 $a_X(r,s)$。下文 $o(1)$ 指固定 $m$，当 $X/t\to\infty$ 时对所有正整数 $t$ 和所有余类一致趋零。由上一节，取误差参数 $\eta>0$，固定假设给的 $h$。当 $X$ 足够大，归一化后两误差至多 $t2^h/X+3\eta$。先令 $X/t$ 足够大，再使 $\eta$ 任意小，就得
$$a_{2X}(r+1,s)=a_X(r,s)+o(1),\qquad a_{3X}(r,s)=a_X(r,s+1)+o(1).$$
对固定非负整数 $a,b$ 迭代，得到 $a_{2^aX}(r,s)=a_X(r-a,s)+o(1)$ 和 $a_{3^bX}(r,s)=a_X(r,s+b)+o(1)$，坐标在模 $m$ 中取值。

任意指定 $a_0,b_0$ 模 $m$，可让 $2^a/3^b$ 任意接近 1，同时 $a\equiv a_0,b\equiv b_0$。事实上 $\alpha=\ln2/\ln3$ 无理，否则出现正幂等式。取 $a=a_0+mu$，正向倍数 $u\alpha$ 的小数部分稠密且任一尾部仍稠密。初等证明是抽屉取得某正倍数模 1 为 $\pm\delta$，$0<\delta$ 任意小，再走 $0,\ldots,\lfloor1/\delta\rfloor$ 个这样的步长即成圆周网，起始位移可任意指定。因此可令 $u\alpha+(a_0\alpha-b_0)/m$ 任意接近某个非负整数 $v$，取 $b=b_0+mv$。

同一集合在两个正前缀长度 $Y\le Z$ 下的比例差至多 $(Z-Y)/Z$，这是把长前缀写成两段平均的凸组合。先按精度固定 $a,b$ 再令 $X/t$ 增大，故 $a_X(r-a_0,s)-a_X(r,s+b_0)=o(1)$。任意两格都能这样比较。对全部 $m^2$ 格求和，每个访客只有一个首达，便得所需结论。误差以 $X$ 为底，未声称对稀疏访客的相对误差。

### 从首入整表到所有小目标共用的例外格

令 $T$ 将正偶数减半，将正奇数 $x$ 送到 $(3x+1)/2$。轨道首次进入集合 $S$ 时，记下落点、步数和此前的奇输入数，允许零步。未进入者记空。给定正整数 $X,L$，将 $[1,kL]$ 分成 $k=\lfloor X/L\rfloor$ 个连续整数格，每格 $L$ 个起点。

**推论。** 若 $(1+\ln L)^3=o(\sqrt{\ln X})$，取 $Y=\lfloor X^{24/25}\rfloor$。除去 $o(k)$ 格后，每一余格的所有起点都进入 $[1,Y]$，且首次进入的三项记录完全相同。于是对每一余格，同时对每个 $A\subseteq[1,Y]\cap\mathbb N$，格内起点要么都不进入 $A$，要么首次进入 $A$ 的三项记录完全相同。特别地，所有满足 $t^3\le X$ 的正整数目标 $t$ 共用这一批例外格。

确实，一旦首次进入 $[1,Y]$ 的记录相同，先前就没有访问 $A$。从共同落点开始的后续轨道完全相同，可直接确定是否进入 $A$、还需多少步及多少个奇输入。这也包括首个落点已经在 $A$ 中的情形。

**先估计未进入的人数。** 取 $H=\lceil\log_2(2X)\rceil$，记 $w_H(x)$ 为前 $H$ 次输入中奇数的个数。用到两条初等估计（PeakWeight 与 PeakArc）
$$
 \sum_{x=1}^{2^H}(12/7)^{w_H(x)}=(19/7)^H,\qquad
 2^H T^H x\le 3^{w_H(x)}(x+2^H-1).
$$
第一式可将前半段每个 $x$ 与 $x+2^{H-1}$ 配对。前 $H-1$ 步输入奇偶相同，第 $H$ 次输入相差奇数，故每对合计贡献前一步权的 $19/7$ 倍。第二式由逐步乘二展开得到，每个第 $j$ 步（从零起）的加项至多贡献 $2^j 3^{w_H(x)}$。

因此 $[1,2X]$ 内满足 $w_H(x)>3H/5$ 的起点至多有 $2^H\gamma^H$ 个，其中
$$
 \gamma=\frac{19}{14}\left(\frac7{12}\right)^{3/5}<1,
 \qquad 19^5 7^3<14^5 12^3.
$$
对其余起点，由 $3^5<2^8$ 及 $2^H<4X$ 得
$$
 T^H x<2\cdot3^{3H/5}=o(X^{24/25}).
$$
所以这些起点均在第 $H$ 步或更早进入 $S=[1,Y]\cap\mathbb N$。若 $F_v$ 数 $[1,2X]$ 内首入落点为 $v$ 的起点，就有
$$
 0\le 2X-\sum_{v\in S}F_v\le 2^H\gamma^H
$$
对充分大的 $X$ 成立。

**再用首入整表估计。** 在 affine-entry-table 中取目标上界 $Y$、上述 $S$、模数 $1$、起始偏移 $0$ 和格长 $L$。此时 $2Y\le X$ 最终成立，$\ln(X/Y)\sim(\ln X)/25$。由增长条件 $L=X^{o(1)}$，故 $kL\sim X$。令 $G_v$ 为整格有完全相同的首入记录且落点为 $v$ 的格数。模数为 $1$ 时仍要先比较未经取模的三项记录。于是
$$
\begin{aligned}
 L\Big(k-\sum_vG_v\Big)
 &\le kL\left(1-\frac{\sum_v F_v}{2X}\right)
    +\sum_v\left|LG_v-\frac{kL F_v}{2X}\right|\\
 &\ll X\left(\gamma^H+(\ln X)^{-1/9}
                      +\frac{(1+\ln L)^3}{\sqrt{\ln X}}\right)=o(X).
\end{aligned}
$$
除以 $kL$ 即得推论。这里先估计整段中未进入目标集的起点总数，因而无需假设一格只要混合就有 $L$ 个访客。

**只用整段强同步的另一条证明。** 若只求所有小目标共用的例外格，可避开对数旋转，直接用 [AnchorFusion.cubic_bound](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/05188fde2b8b58a28586ae8ee7c94ed7e1f78602/lean/Conjectures/Collatz/BasinAnchor/Cubic.lean#L57)。对任意正整数 $y$ 满足 $2y\le X$，设 $B$ 为存在某个 $A\subseteq[1,y]\cap\mathbb N$ 使格内首入记录不一致的格数，全空视为一致。则
$$
 B\ll k\,\frac{(1+\ln L)^3}{\sqrt{\ln(X/y)}}.
$$
这里不要求每格都有人访问 $[1,y]$。

令 $z=\ln(X/y)$。$k=0$ 或 $z<8$ 时结论显然。其余情形取 $h=\lfloor\frac12\log_2(X/y)\rfloor$。去掉首格及含有不超过 $y2^h$ 的起点的格，总长至多 $y2^h+2L$。余下起点在时刻 $0$ 至 $h$ 都大于 $y$，因为 $x\le2^jT^jx$。若一格的第 $h$ 步末点及此前奇输入数都一致，后续轨道相同，便同时满足所有 $A$ 的要求。

若一格未达到上述同步，则从前一格的每个起点取长度 $2L$ 的连续起点段，都包含该格，因而全部同步失败。不同格对应的前格不交。失败与否按 $2^h$ 周期重复，因为每个起点增加 $2^h$ 后前 $h$ 个输入的奇偶不变，第 $h$ 步末值增加 $3^{w_h(x)}$。由立方对数估计，每个周期的失败起点数为 $O(2^h(1+\ln(2L))^3/\sqrt h)$。用 $2^h\le X$ 得
$$
 LB\ll \sqrt{Xy}+2L+X(1+\ln L)^3/\sqrt z.
$$
第一项为 $Xe^{-z/2}$。当 $L\le\sqrt X$ 时 $L/X\le e^{-z/2}$，否则 $\ln L\ge z/2$。故前两项均能吸收，又 $kL\ge X/2$，从而得到所述格数估计。

取 $y=\lfloor X^{1/3}\rfloor$ 即覆盖原有的共同例外格结论（basin-moving-cells），无需要求 $L$ 单调或趋于无穷。取 $y=Y$ 并加上前述未进入人数估计，也得到本文开头的推论，因为全空格至多有 $2^H\gamma^H/L$ 个。整表估计另给每个首入点和两项余类的联合质量，单靠格内同步还不提供这一分布。

### 取回短窗结果

令 $Z=\ln X$，取 $t\le\sqrt X$，$l=\lceil\exp(Z^{1/9})\rceil$，$k=\lfloor\lfloor 2X/Z^{1/10}\rfloor/l\rfloor$。有 $kl\sim 2X/Z^{1/10}$，且 $Z/2\le z\le Z$。当 $X$ 充分大时可取 $a=X$，也可在 $[1,2X]$ 里平移整个窗口。将上界除以 $kl$ 得
$$
 \sum_{v,r,s}\left|\frac{G_{vrs}}{k}-\frac{F_v}{2Xm^2}\right|
 \ll m^{11/9} Z^{-1/90}+Z^{-1/15}.
$$
所以只要 $m=o(Z^{1/110})$，不论看完数据后怎样选择一批三元标签，所选整格比例与对应主项之差都趋于零。可以让目标数增长到 $\lfloor\sqrt X\rfloor$。碰到 $F_v$ 很小的单个落点，估计仍是绝对误差。

若对整个集合的访客有 $\sum_v F_v\ge c X$，其中 $c>0$ 固定，则取 $m=o(Z^{1/290})$，上式右侧再乘 $m^2$ 仍趋于零。此时对每对余类，合并所有落点后的整格比例都以一致的相对误差趋近 $\sum_v F_v/(2Xm^2)$。例如集合一直含有某个固定的、不被 3 整除的正奇数时，所需的总量下界由 [BasinUnitDensity](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a2d42745af38634255231671521f2cec9a9661ce/lean/Conjectures/Collatz/BasinUnitDensity.lean#L14) 得到。即使别的点先被访问，此下界仍适用于首次进入整个集合的起点总数。

若取单目标、模数 1，上界给的是首入记录完全一致的整格比例。只问格内是否所有点都到，或是否至少一点到，都只可能多计原始记录不一致的格。证明末段已经同时控制了这些格。主项随 $X$ 变化，以上推导不要求访问密度收敛。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2; let R : Finset ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun S x v u w => v ∈ S ∧ T^[u] x = v ∧ (∀ j : ℕ, j < u → T^[j] x ∉ S) ∧ w = (Finset.range u).sum (fun i => T^[i] x % 2); let cnt : ℕ → (ℕ → Prop) → ℝ := fun n p => ((@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card : ℝ); ∃ C : ℝ, 0 < C ∧ ∀ (X t m l a k : ℕ) (S : Finset ℕ), 0 < t → 2 * t ≤ X → 0 < m → 0 < l → a + k * l ≤ 2 * X → S ⊆ Finset.Icc 1 t → let z := Real.log ((X : ℝ) / (t : ℝ)); let F : ℕ → ℝ := fun v => cnt (2 * X) (fun i => ∃ u w : ℕ, R S (i + 1) v u w); let G : ℕ → ℕ → ℕ → ℝ := fun v r s => cnt k (fun j => ∃ u w : ℕ, u % m = r ∧ w % m = s ∧ ∀ i : ℕ, i < l → R S (a + j * l + i + 1) v u w); S.sum (fun v => (Finset.range m).sum (fun r => (Finset.range m).sum (fun s => |(l : ℝ) * G v r s - (k : ℝ) * l * F v / (2 * (X : ℝ) * (m : ℝ) ^ 2)|))) ≤ C * X * (Real.rpow ((m : ℝ) ^ 11 / z) (1 / 9) + (1 + Real.log (l : ℝ)) ^ 3 / Real.sqrt z))
~~~

</details>
