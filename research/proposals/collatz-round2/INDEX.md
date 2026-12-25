# 第二辑题目索引

题号统一加前缀 `L-collatz-`。**★** 表示可直接进入的大题，**条件** 表示只证所列蕴涵。前置栏只写同一节内的后缀。专题中的排列顺序不限制选题。分数为拟定起评分，实际领取状态以平台为准。

[研究地图](README.md) · [条件与边界](QUESTIONS.md) · [双语目标](tasks.json) · [可复用证明](reuse/README.md)

|专题|题量|独立大题|无登记前置|中等|困难|条件|
|---|---:|---:|---:|---:|---:|---:|
|[逆间距计数](guides/gap.md)|14|5|9|2|12|0|
|[一致倍增](guides/boost.md)|10|4|5|2|8|3|
|[峰高与首入](guides/scale.md)|11|5|7|1|10|1|
|[互异奇弧](guides/shell.md)|14|6|10|1|13|5|
|[周期点与峰高](guides/ridge.md)|15|5|7|4|11|5|
|[区间像集](guides/image.md)|14|4|10|5|9|4|
|[四次矩](guides/moment.md)|14|7|11|2|12|4|
|[前驱密度](guides/grid.md)|14|7|12|5|9|5|
|[谷数证书](guides/valley.md)|12|3|10|4|8|2|
|合计|118|46|81|26|92|29|

## 逆间距计数 · gap

[专题导读](guides/gap.md) · 参考首轮模块 `ReturnEndpoint`、`ReturnQuotient`、`ReturnError`、`ReturnWord`

|题号|任务|类型|难度|分|前置|
|---|---|---|---|---:|---|
|`gap-uniform`|**★** 末点计数的线性平移二项式界|终点|困难|12|—|
|`gap-relative`|**★** 末点计数的显式相对误差|终点|困难|12|—|
|`gap-odd`|**★** 奇起点对指定末点的贡献上界|终点|困难|11|—|
|`gap-cover`|**★** 14k≤5n 时覆盖全层单位末点|终点|困难|11|—|
|`gap-weight`|**★** 可调指数权下的末点计数界|终点|困难|11|—|
|`gap-rank`|合法逆间距的排序与界限|引理|中等|5|—|
|`gap-last`|按末次奇输入拆分起点|引理|困难|12|—|
|`gap-fibre`|逆间距计数与真实起点数相等|引理|困难|12|`last`|
|`gap-coding`|逆间距按秩编码的精确重数|引理|困难|13|`rank`|
|`gap-boxes`|任意单位末点的双侧二项式界|引理|困难|13|`coding`、`rank`|
|`gap-convex`|模9合法间距的凸权求和界|引理|中等|3|—|
|`gap-selection`|可变层与可变末点集的总量渐近式|引理|困难|12|`relative`|
|`gap-critical`|平方根层数下的末点计数范围|引理|困难|12|`uniform`|
|`gap-short`|五段逆推的延续预算与反例|引理|困难|11|—|

## 一致倍增 · boost

[专题导读](guides/boost.md) · 参考首轮模块 `ReturnEndpoint`、`ReturnFixed`、`ReturnBand`

|题号|任务|类型|难度|分|前置|
|---|---|---|---|---:|---|
|`boost-capacity`|**★** 延长步数后同一末点的起点数比较|终点|困难|13|—|
|`boost-packet`|**★** 倍长单射保留末段奇状态|终点|困难|11|—|
|`boost-holder`|**★** 赫尔德不等式给出的两表计数界|终点|困难|11|—|
|`boost-cutoff`|**★** 一次倍增检验限制短周期点高度|条件|困难|12|—|
|`boost-transfer`|把尾段比较推广到整条逆路径|条件|中等|3|—|
|`boost-dilation`|有理伸缩下的末点加权和|引理|困难|13|`capacity`|
|`boost-entropy`|两表比值对平均奇步数的限制|引理|中等|5|`dilation`|
|`boost-budget`|倍增估计的低层补偿项|引理|困难|13|`capacity`、`dilation`|
|`boost-window`|由两表计数排除指定末点层|条件|困难|13|`budget`|
|`boost-spectrum`|逐个高度阈值的倍增判据|终点|困难|12|`cutoff`|

## 峰高与首入 · scale

[专题导读](guides/scale.md) · 参考首轮模块 `ReturnPeak`、`PeakBoundedK`、`PeakLength`、`ReturnLayer`、`ReturnPolynomial`、`PeakPoints`

|题号|任务|类型|难度|分|前置|
|---|---|---|---|---:|---|
|`scale-profile`|**★** 首入表随峰高变化的双侧界|终点|困难|13|—|
|`scale-height`|**★** 多项式峰高与准多项式首入数|终点|困难|12|—|
|`scale-subexp`|**★** 峰高与首入数的次指数判据|终点|困难|11|—|
|`scale-index`|**★** 任意次线性尺度的上极限换算|终点|困难|11|—|
|`scale-cutoff`|**★** 首入系数不超过20/19与周期点有限|终点|困难|11|—|
|`scale-envelope`|回返上限内的峰值与层数|引理|中等|5|—|
|`scale-census`|按各圈峰值汇总首入下界|引理|困难|12|—|
|`scale-population`|由首入数限制高周期点总数|引理|困难|13|`envelope`、`census`|
|`scale-sample`|一次首入抽样约束所有短圈|引理|困难|13|`envelope`、`profile`|
|`scale-window`|峰高幂界失效与整段超限|终点|困难|13|`sample`、`height`|
|`scale-recover`|由单项首入数渐近恢复峰高对数|条件|困难|13|`envelope`、`profile`|

## 互异奇弧 · shell

[专题导读](guides/shell.md) · 参考首轮模块 `ArcShell`、`ArcAncestor`、`ArcSquareExcess`、`ArcRareCost`、`ArcCostCap`

|题号|任务|类型|难度|分|前置|
|---|---|---|---|---:|---|
|`shell-power-barrier`|**★** 高度 M⁵≤K⁸ 下的两项无条件下界|终点|困难|11|—|
|`shell-strip-coupling`|**★** 奇弧平移矩阵与逐边承载上限|引理|困难|12|—|
|`shell-bulk`|**★** 从短窗假设到低超额奇弧上界|条件|困难|11|—|
|`shell-frequency`|**★** 短窗下按异常边数扣除的长度界|条件|困难|11|—|
|`shell-square`|**★** 短窗假设下的平方高度三项下界|条件|困难|11|—|
|`shell-family`|**★** 多条互异奇弧共用一次短窗上界|条件|困难|11|—|
|`shell-tilted-dictionary`|正整数字的赋值与超额加权和|引理|中等|4|—|
|`shell-reverse-packing`|逆读奇弧的加权终点计数|引理|困难|13|`tilted-dictionary`|
|`shell-censored-jensen`|删去部分质量后的两条詹森不等式|引理|困难|13|—|
|`shell-local-entropy`|只计低点附近超额的访问上界|终点|困难|13|`reverse-packing`、`censored-jensen`|
|`shell-clean-entropy`|删去异常历史后的低点计数|终点|困难|13|`reverse-packing`、`censored-jensen`|
|`shell-product-drift`|互异奇弧的立方乘积上界|引理|困难|11|—|
|`shell-weight-reserve`|逆读块的回升与异常次数界|引理|困难|11|—|
|`shell-transfer`|短窗得分推出三项有限估计|条件|困难|13|`censored-jensen`、`strip-coupling`|

## 周期点与峰高 · ridge

[专题导读](guides/ridge.md) · 参考首轮模块 `PeakPoints`、`PeakSmallPower`、`PeakHarmonic`、`PeakWitnesses`、`PeakAscent`

|题号|任务|类型|难度|分|前置|
|---|---|---|---|---:|---|
|`ridge-moment`|**★** 本原圈漂移的 19/20 次矩|终点|困难|12|—|
|`ridge-clocks`|**★** 限定既约偏差后的实际时钟数|终点|困难|11|—|
|`ridge-grid`|**★** 公因数修正的整圈对数带计数|终点|困难|11|—|
|`ridge-arc`|**★** 跨周期短弧的对数带计数|终点|困难|12|—|
|`ridge-variation`|**★** 多段净爬升与最低点漂移的联合界|终点|困难|11|—|
|`ridge-packing`|平移区间内的全体周期点数|条件|中等|5|—|
|`ridge-cover`|多区间覆盖的圈内访问上界|条件|中等|4|`packing`|
|`ridge-truncation`|保留圈重数的截断漂移总和|条件|困难|13|`packing`|
|`ridge-wedge`|窄带中不同有理斜率的计数|引理|中等|4|—|
|`ridge-directions`|按既约分母计数周期斜率|终点|困难|13|`moment`、`wedge`|
|`ridge-exception`|略去一个斜率后的周期总数界|条件|困难|13|`truncation`|
|`ridge-multiples`|固定既约斜率的周期倍数|条件|中等|5|`truncation`|
|`ridge-mass`|短弧近底倒数和的显式上界|引理|困难|13|`arc`|
|`ridge-wings`|同一高峰两侧的奇偶步数约束|引理|困难|13|`mass`|
|`ridge-square`|平方谷高下的峰前偶步与峰后奇步|终点|困难|13|`wings`|

## 区间像集 · image

[专题导读](guides/image.md) · 参考首轮模块 `EscapeBlock`、`EscapeWindow`、`EscapeSample`、`EscapeLargeLayers`、`ReturnShift`

|题号|任务|类型|难度|分|前置|
|---|---|---|---|---:|---|
|`image-uniform-curve`|**★** 任意轮数下的带奇重像数界|引理|困难|11|—|
|`image-critical-potential`|**★** 任意中心的临界加权访问和|引理|困难|11|—|
|`image-weighted-iteration`|**★** 代表权矩控制下的指数与步数递推|条件|困难|12|—|
|`image-mixed-clocks`|**★** 两种矩假设下的三档像数界|条件|困难|11|—|
|`image-layer-restart`|按奇步数分层的余程像对计数|引理|中等|3|—|
|`image-tilted-atom`|全奇步层的倾斜二项式界|引理|中等|4|—|
|`image-entropy-contraction`|同一常数下的熵指数递推|引理|困难|12|`tilted-atom`|
|`image-first-drop`|倍率首次下穿时的奇步数与误差|引理|中等|5|—|
|`image-fiber-maxima`|所有阈值共用的最大权代表|引理|中等|3|—|
|`image-stopped-cover`|用首次下穿日期覆盖末像对|引理|困难|12|`first-drop`|
|`image-actual-minima`|从尾段倍率估计真实最低值矩|引理|中等|3|—|
|`image-three-reads`|三次起读约束的严格数值下界|引理|困难|12|—|
|`image-slice-lift`|浅层等权证书推出代表权矩界|条件|困难|13|`first-drop`、`three-reads`|
|`image-escape-series`|长窗代表权下的临界访问级数|条件|困难|12|`weighted-iteration`|

## 四次矩 · moment

[专题导读](guides/moment.md) · 参考首轮模块 `EscapeParityCode`、`ReturnWord`

|题号|任务|类型|难度|分|前置|
|---|---|---|---|---:|---|
|`moment-prefix-block`|**★** 带置换和收缩的任意偶次矩界|终点|困难|11|—|
|`moment-paired-shifts`|**★** 同律位移差的四路自相关上界|终点|困难|11|—|
|`moment-future-records`|**★** 全未来增长纪录的逐前缀计数|终点|困难|12|—|
|`moment-abel-transfer`|**★** 固定窗口的阿贝尔加权下界|终点|困难|12|—|
|`moment-large-spectrum`|**★** 逐层大系数计数与实阶谱和下界|终点|困难|11|—|
|`moment-sparse-law`|**★** 三幂相容概率表的稀疏谱反例|终点|困难|11|—|
|`moment-twisted-test`|**★** 双窗口扭曲递推的增长率检验|条件|困难|11|—|
|`moment-mixed-character`|低位等和条件下的钟差字符|引理|困难|11|—|
|`moment-folded-weight`|半周期谱的奇频消失与单频上界|引理|中等|3|—|
|`moment-window-cost`|四次根递推的任意起点窗口界|引理|中等|4|—|
|`moment-triple-mixing`|字符递推推出三钟窗口平均等分|条件|困难|12|`window-cost`|
|`moment-convolution`|加权非负谱与多重卷积零点|引理|困难|11|—|
|`moment-dense-dates`|正比例日期上的全高层谱矩下界|条件|困难|12|`future-records`|
|`moment-abel-haar`|增长率为一与阿贝尔消频等价|条件|困难|12|`abel-transfer`|

## 前驱密度 · grid

[专题导读](guides/grid.md) · 参考首轮模块 `BasinCellTransfer`、`BasinCellsToDense`、`BasinDenseToO1`、`BasinOddClock`

|题号|任务|类型|难度|分|前置|
|---|---|---|---|---:|---|
|`grid-anchor-rate`|**★** 同步假设下的锚点失败率|条件|困难|11|—|
|`grid-rotation-modulus`|**★** 分离条件下的周期函数振幅界|条件|困难|11|—|
|`grid-log-variation`|**★** 用相邻变化数估计对数网格变差|引理|困难|11|—|
|`grid-affine-rate`|**★** 前缀割线拟合的对数误差界|条件|困难|11|—|
|`grid-cubic-count`|**★** 奇前驱数的全高度立方根下界|引理|困难|11|—|
|`grid-word-energy`|**★** 变词长逆路径权的一阶与二阶矩|引理|困难|11|—|
|`grid-smooth-density`|**★** 平滑词权下界推出奇前驱正密度|条件|困难|11|—|
|`grid-two-lifts`|两次平移的弱相遇刻画强相遇|引理|中等|4|—|
|`grid-interval-count`|任意区间弱失败数的双向估计|引理|中等|5|`two-lifts`|
|`grid-label-changes`|相邻同步控制访问标记的变化数|条件|中等|5|`interval-count`|
|`grid-rational-block`|有理逼近分母上的旋转增量界|引理|困难|11|—|
|`grid-remove-log-weight`|从对数格长还原整数访问计数|引理|中等|3|—|
|`grid-fresh-root`|六步内找到不回返的奇前驱|引理|中等|3|—|
|`grid-decode-word`|由末端同余恢复奇步间隔词路径|引理|困难|11|—|

## 谷数证书 · valley

[专题导读](guides/valley.md) · 参考首轮模块 `PeakHarmonic`、`PeakLength`、`PeakLog`、`ArcFirstDip`

|题号|任务|类型|难度|分|前置|
|---|---|---|---|---:|---|
|`valley-layers`|**★** 从互补弧的奇步上界限制整圈漂移|条件|困难|11|—|
|`valley-relative`|**★** 跨多种前缀步数的相对误差界|引理|困难|11|—|
|`valley-terminal`|**★** 用分组余数与下降表排除谷段分支|条件|困难|11|—|
|`valley-compress`|按偶转奇事件分解快捷周期|引理|困难|11|—|
|`valley-replay`|从谷段表还原轨道与全程下界|引理|困难|11|—|
|`valley-product`|开放谷弧的乘积恒等式与双侧界|引理|中等|5|—|
|`valley-strip`|用有符号行列式唯一解码周期步数|引理|困难|12|`product`|
|`valley-packing`|短环距点集的精确最大基数|引理|中等|3|—|
|`valley-crossing`|从分级门槛找出可整除的起跳谷|引理|中等|3|—|
|`valley-absolute`|可选末段修正的绝对误差界|引理|困难|12|`product`|
|`valley-group`|把整组实数误差化为双侧余数筛|引理|中等|3|—|
|`valley-bits`|用互素逼近筛除不合格的修正位段|引理|困难|11|—|
