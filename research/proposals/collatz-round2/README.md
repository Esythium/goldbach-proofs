# Collatz 第二辑 · 从哪一道大题开始

**想直接证明一个有用的定理，可以从下面 9 题里选一题。** 每题都能单独开工。每份导读里也有短一些的任务，适合先把关键步骤做成可复用引理。完整题号以 `L-collatz-` 开头，表中省去了这个前缀。

[全部题目与前置关系](INDEX.md) · [首轮 78 份证明与 5 个 Lean 示例](reuse/README.md) · [未解前提与反例边界](QUESTIONS.md) · [双语题面和 Lean 类型](tasks.json)

下载整个目录后，打开 [reader.html](reader.html) 即可离线搜索、复制 Lean 目标或浏览依赖。GitHub 文件预览不执行互动页面。这里是选题资料，领取及状态以[研究台](https://www.goldbach.tech/problems/collatz/?lang=zh)为准。选题页中的“独立大题”表示无需等待本批其他题先通过，仍要证明题中所述的全部内容。

|想研究的问题|直接入口|交付之后能做什么|
|---|---|---|
|周期点会不会无界|[scale-cutoff](guides/scale.md)|用首入数增长系数等价刻画 F₃，保留上极限的端点|
|长度翻倍时能否保住原来轨道的一部分|[boost-packet](guides/boost.md)|把单末点多重计数升级成对全部起点同时成立的带标签单射|
|多少步才能覆盖每个许可末点|[gap-cover](guides/gap.md)|由固定长度的模 729 检验推出所有 $14k\le5n$ 的覆盖|
|正周期点集合有多稀|[ridge-moment](guides/ridge.md)|对任意有限批不同本原圈，控制漂移量的 $19/20$ 次矩，不合并同一对时钟的圈|
|没有高峰的长奇弧能否长期避开异常边|[shell-power-barrier](guides/shell.md)|在 $M^5\le K^8$ 和明确长度门槛下，分别约束超额与异常边数，无需短窗假设|
|区间演化多轮后还剩多少种末像与奇重组合|[image-uniform-curve](guides/image.md)|得到常数不随重启轮数增长的界，用于单轨道访问计数|
|四次矩方法会在哪里失效|[moment-sparse-law](guides/moment.md)|构造所有层相容的稀疏谱，反驳把弱频谱信息直接放大成指数计数的捷径|
|每个合格目标至少有多少奇前驱|[grid-cubic-count](guides/grid.md)|证明所有 $X\ge t$ 有 $X\le7524tN(t,X)^3$，再研究从幂次到正密度的缺口|
|怎样让一次筛选覆盖整组谷段|[valley-relative](guides/valley.md)|建立横跨前缀步数的相对误差界，供后续整组排除证书调用|

## 同一个猜想，三种不同的交付

沿快捷映射 $T(2u)=u,\ T(2u+1)=3u+2$ 反复前进。任一正整数轨道一旦有重复点，就进入某个正周期。若每条轨道都有重复点且只有 $1\leftrightarrow2$，则完整猜想成立。两件事需要分别证明。

* **控制逃逸。** `image` 控制一条无重复轨道能访问给定窗口多少次，`moment` 研究随机余项、时钟与谱估计。还需把分布估计传到实际整数轨道并排除无限逃逸。`grid` 从反方向研究哪些起点能访问固定目标。密度论证要仔细区分“几乎所有”和“每一个”。
* **控制周期的规模。** `gap` 与 `boost` 研究固定末点和首入计数。`scale` 把首入数的增长尺度与峰高及 F₃ 相连。`ridge` 用周期点的稀疏性限制一批圈。F₃ 只说所有正周期点有共同上界，仍允许有限多个非平凡圈。
* **排除具体周期。** `shell` 研究一段互异奇点中大赋值边必须出现多少次。`valley` 改用连续上升、下降段，给出开弧也可用的证书条件。一次有限证书必须说明范围和未覆盖的分支。

## 一个可检验的例子

研究单末点计数时，把起点限制在 $[2^n,2^{n+1})$，记 $N_n(y)$ 为恰走 $n$ 步落在 $y$ 的起点数。若 $3^k<y<2\cdot3^k$ 且 $3\nmid y$，则拟证明的两侧界为

$$
\binom{\max(0,n+2-3k)}k \le 2\cdot3^{k-1}N_n(y) \le \binom{n+2k-1}k,\qquad k\ge1.
$$

试把 $n=5,y=47$ 代入。这里 $k=3$，枚举 $32\le x<64$ 得到 54 和 55 两个起点。此时中项是 36，上界为 120。若改为逆推，必须区分最后一次逆奇步和还要继续逆推的步。对状态 $z=11$，需要继续逆推时最先合法的两个间距是 1 和 3。把第 $j$ 个间距一概下界为 $3j-2$ 会在 $j=2$ 出错。见[修正与凸性求和](guides/gap.md)。

## 使用方式

1. 从 [INDEX.md](INDEX.md) 或离线页按题号查题。先读精确目标，想自行探索可暂时略过证明提示。相关模块是可选参考，`depends_on` 才是本次登记的前置。
2. 形式化前用 [lookup.py](reuse/lookup.py) 查询旧证明的真实类型与模块。题面中的 ℕ 减法会截零，圈的最小正周期、奇步数、谷数是不同的量。核对能否在本题环境导入相关模块。
3. 若准备数值检查，使用 Python 3.11 标准库执行下表脚本。有限检查只用于定位错误和核对参数。提交证明需要去掉占位证明并按研究台规则检查。

|脚本|检验内容|
|---|---|
|[experiments.py](experiments.py)|正向、逆向、双侧界和倍增，含 $z=11$ 的反例|
|[verify_gap.py](guides/verify_gap.py)|模 729 及各小层末点|
|[verify_boost.py](guides/verify_boost.py)|起点、标签与容量比较|
|[verify_shell.py](guides/verify_shell.py)|熵界常数、块权样例|
|[verify_grid.py](guides/verify_grid.py)|相邻变化、网格与变长逆词|
|[verify_valley.py](guides/verify_valley.py)|闭合与开弧的差异、环距子集|

**English.** Start with the [task index](INDEX.md) or open the downloaded [reader](reader.html). All 118 entries have bilingual statements, hints and exact Lean goals. The 46 featured problems have no listed prerequisites. An implication asks for the implication only. In particular, the first-entry criterion does not prove F₃, and F₃ alone would neither exclude every nontrivial cycle nor rule out escaping trajectories. The [reuse kit](reuse/README.md) links to frozen Lean sources. For the first collection see the [original route map](https://github.com/Esythium/goldbach-proofs/blob/7c9445915fd4044de47845618328794ee011cdc7/research/proposals/collatz-recurrence/README.md).
