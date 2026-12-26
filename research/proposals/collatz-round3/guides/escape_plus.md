# 简单段的两个方向与异步会合

[全辑索引](../README.md) · [同一高度带两次访问之间能隔多久](escape.md) · [高位会合的时钟误差](escape_extra.md)

本页列出数学题面和研究提示。折叠的 Lean 部分是需要证明的命题类型。条件定理只证明显式前提下的结论。

- [末端最低的简单段与全后缀倍率的等价判别](#escape-suffix-code)　等价定理
- [同一高位整块内两种最低端的精确计数](#escape-floor-census)　数学推导
- [整块旋转下界取等的充要时钟条件](#escape-rotation-equality)　等价定理
- [只检验一支走一步的会合就能控制所有简单段](#escape-fork-short)　等价定理
- [有限族两两限时会合的公共末点及奇输入数差](#escape-merge-deadlines)　数学推导
- [非负对称配对核按单个高度判别一致可积性](#escape-height-criterion)　等价定理
- [按高度分组时远组配对的最小通用系数](#escape-far-constant)　等价定理
- [按到达箱合并平移质量的配对矩界](#escape-shift-pooling)　数学推导

T 把正偶数减半，把正奇数 y 送到 (3y+1)/2。写 xᵢ=Tⁱx，W(x,j) 数 0≤i<j 的奇输入。称 x₀,…,xₙ 两两不同为简单段。若两端较小者为全段最低点且大端至多为小端的 4 倍，称为合格段。以起点为最低点记 G，以终点为最低点记 D。对正长度，G 与 D 不相交。

### 整块上行计数的两件准备

一个奇偶字为长度 n 的 0、1 序列，1 对应奇输入。任意连续 2ⁿ 个正整数恰各实现一个不同的字。若两数给出同字，共有 k 个奇步，则 n 步后差值乘 2ⁿ 等于原差值乘 3ᵏ，故 2ⁿ 整除原差值。整块内原差只能为零，由基数相同即得双射。

对 n≥1，x≥2n·2ⁿ，G 等价于每个非空前缀纯倍率 3^W(x,j)/2ʲ 大于 1，且全长纯倍率小于 4。事实上任一长 d≤n 的子段从 a 到 b，有 w 个奇输入，各输入至少 h 时，逐步乘得

3^w a/(2^d b)=∏_{奇输入 y}(1−1/(3y+1)) ∈ [1−n/(3h),1]。

若满足 G，取 h=x，前缀得 3^w≥2^d−1/6，由整数性及奇偶性得到严格下界。末端倍率至多 4，奇偶性使其严格。反过来，正前缀倍率条件使一切非空前缀终点都严格高于 x。若 xₙ>4x，则 3^W(x,n)>4·2ⁿ−2/3，与末端倍率上界冲突。若有重复，重复段满足 2^d−1/6≤3^w≤2^d，亦不可能。以下计数只在所列高起点范围使用这些判别。

## escape-suffix-code

**末端最低的简单段与全后缀倍率的等价判别**　等价定理　[L-collatz-escape-suffix-code](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-escape-suffix-code)

正整数上的 T 在偶数处取半，把奇数 y 送到 (3y+1)/2。从 x 出发写 xᵢ=Tⁱx。给定整数 n≥1，x≥8n·2ⁿ。以 z=xₙ 记末值，W 数前 n 个输入中的奇数，wⱼ 数第 n−j 至 n−1 项中的奇数。证明以下条件等价。其一是第 0 至 n 项互异且都不低于 z，同时 x≤4z。其二是每个 1≤j≤n 都有 3^wⱼ&lt;2ʲ，且 2ⁿ≤4·3^W。

<details><summary>English statement and starting points</summary>

On positive integers T halves even inputs and sends odd y to (3y+1)/2. Write xᵢ=Tⁱx. Take integers n≥1 and x≥8n·2ⁿ. Set z=xₙ. Let W count odd values among x₀ through xₙ₋₁ and let wⱼ count odd values xᵢ with n−j≤i&lt;n. Prove the equivalence of two conditions. First, the terms from x₀ through xₙ are distinct and all at least z, with x≤4z. Second, 3^wⱼ&lt;2ʲ for every 1≤j≤n and 2ⁿ≤4·3^W.

In an affine composition each odd step contributes half the multiplier of the suffix following it. Bound these contributions using all the suffix tests, then use the integer gap to exclude a suffix starting at or below the endpoint. Check internal repetitions and the equality case of two even steps. Prove both implications or give a full admissible trajectory with different truth values. This enables counts of descending segments in whole blocks. A failure would require tracking affine corrections in the reversed word count. There is no claim that each prescribed endpoint realizes all admissible words.

</details>

**如何着手**　已知逐步复合可把每个奇步的加项写成其后纯倍率的一半。先用后缀条件压缩这些加项，再由整数空隙排除后缀起点低于或等于末点。还须检查内部重复及两个偶步的边界等号。须证明两向或给出达标起点上真值不同的完整轨道。这样便能把下降段纳入整块奇偶字计数。若失效，逆序字计数就需要保留仿射校正。此处没有声称每个给定末值都实现所有通过筛选的字。

**纸面推导**

先证必要性。长 j 后缀从 a 到 z，直接复合各步有 z≥3^w a/2ʲ。由 a≥z 且 2ʲ 与 3^w 奇偶不同，故 3^w<2ʲ。全段各输入均至少 z≥x/4≥2n·2ⁿ，奇步校正乘积 3^W x/(2ⁿz) 至少为 1−n/(3z)≥1−1/(6·2ⁿ)。结合 x≤4z 得 4·3^W≥2ⁿ−1/6，整性给出所需不等式。

反过来，末值 z≥3^W x/2ⁿ≥x/4≥2n·2ⁿ。展开任意长 j 后缀，得到 z=(3^w/2ʲ)a+E。每个奇步的截距 1/2 乘其后剩余后缀的纯倍率，空后缀倍率为 1，非空时由假设小于 1，所以 E≤j/2。若 a≤z，因 3^w≤2ʲ−1 则 z≤z−z/2ʲ+j/2<z，矛盾。故终点严格最低。对可能重复的长 d>0 子段，以 z 为输入下界使用同一乘积估计，得 2^d−1/6≤3^w≤2^d，奇偶性排除。全长下界取等迫使 W=0 且 n=2，此时恰为连续两次减半。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let S : ℕ → ℕ → Prop := fun x n => ∀ i j : ℕ, i < j → j ≤ n → T^[i] x ≠ T^[j] x; let W : ℕ → ℕ → ℕ := fun x n => ((Finset.range n).filter (fun i => T^[i] x % 2 = 1)).card; let D : ℕ → ℕ → Prop := fun x n => S x n ∧ (∀ i : ℕ, i ≤ n → T^[n] x ≤ T^[i] x) ∧ x ≤ 4 * T^[n] x; ∀ n x : ℕ, 0 < n → 8 * n * 2 ^ n ≤ x → (D x n ↔ ((∀ j : ℕ, 0 < j → j ≤ n → 3 ^ W (T^[n - j] x) j < 2 ^ j) ∧ 2 ^ n ≤ 4 * 3 ^ W x n)))
~~~

</details>

## escape-floor-census

**同一高位整块内两种最低端的精确计数**　数学推导　[L-collatz-escape-floor-census](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-escape-floor-census)

正整数上的 T 在偶数处取半，把奇数 y 送到 (3y+1)/2。对非负整数 j,k 定义非负整数表 U,V，第 0 行均仅 k=0 处为 1，其余为 0。第 j≥1 行各表取本表上一行第 k 和 k−1 列之和，负列为 0。随后若 3ᵏ≤2ʲ 就把 U 的该格清零，若 3ᵏ≥2ʲ 就把 V 的该格清零。取整数 n≥1，b≥8n·2ⁿ。计数 b≤x&lt;b+2ⁿ 中从 x 走 n 步全程互异、较低端为全程最低且较高端至多为较低端 4 倍的起点。证明所求恰等于第 n 行 0≤k≤n 中满足 3ᵏ&lt;4·2ⁿ 的 U 格之和，加上满足 2ⁿ≤4·3ᵏ 的 V 格之和。

<details><summary>English statement and starting points</summary>

On positive integers T halves even inputs and sends odd y to (3y+1)/2. Define nonnegative integer arrays U and V for integers j,k≥0, each with initial row 1 at k=0 and 0 elsewhere. In row j≥1 add columns k and k−1 of the preceding row of the same array, using 0 for negative columns. Then clear the entry of U if 3ᵏ≤2ʲ and of V if 3ᵏ≥2ʲ. For integers n≥1 and b≥8n·2ⁿ count starts b≤x&lt;b+2ⁿ with all n+1 terms distinct, the lower endpoint a minimum and the higher endpoint at most four times the lower. Prove that the answer is the sum in row n over 0≤k≤n of the U entries with 3ᵏ&lt;4·2ⁿ plus the V entries with 2ⁿ≤4·3ᵏ.

Whole block parity coding assigns a unique integer to each word. Read words forward for a minimum at the start and backward for a minimum at the end, updating the odd count using the new bit. Prove that the reverse prefix test really puts the endpoint at the minimum, and that there is no double counting. Give an identity valid for every admissible block or specific n,b with disagreeing table and direct counts. The formula reduces exponential enumeration to quadratically many entries. A mismatch would call for checking orientation or boundary cases and would give no long duration estimate on its own.

</details>

**如何着手**　整块奇偶编码给每个字恰好一个整数代表。把起点最低的字顺读，把终点最低的字逆读，按新加入的位更新奇输入数。重点是从反序前缀条件推出真整数末点最低，还要证明两类不重数。请给出任意整块的恒等式证明，或给出具体 n、b 及递推和逐起点枚举的不同结果。成功可把指数规模整块检验化成二次数量的表格状态。若不符，需定位丢失的方向或边界，不能直接断定长时差存在。

**纸面推导**

用整块编码及上行判别。正长度简单段不可能两端相等，故按最低端方向分成两类。上行字的每个非空前缀倍率都大于 1。按末位为 0 或 1 拆分，并对新前缀检验 3ᵏ>2ʲ，从空字归纳得到 U。下降方向用 [escape-suffix-code](#escape-suffix-code)，因 $x\ge b\ge8n\cdot2^n$，其高度条件满足。全长条件 $2^n\le4\cdot3^k$ 不可改成严格不等式，等号正好对应 $n=2$、两个输入全偶。

反读原字，不改变总奇重，每个非空后缀都变成一个非空前缀，所需纯倍率小于 1。用同样的末位递推得到 V。两张表各自在最后一行再作全长倍率检验。整块代表只对原字使用，反读无需给定末点求逆。由此相加恰得所求。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let S : ℕ → ℕ → Prop := fun x n => ∀ i j : ℕ, i < j → j ≤ n → T^[i] x ≠ T^[j] x; let R : ℕ → ℕ → Prop := fun x n => S x n ∧ max x (T^[n] x) ≤ 4 * min x (T^[n] x) ∧ (∀ i : ℕ, i ≤ n → min x (T^[n] x) ≤ T^[i] x); let B : (ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ := fun F j k => F j k + (if k = 0 then 0 else F j (k - 1)); ∀ U V : ℕ → ℕ → ℕ, (∀ k : ℕ, U 0 k = (if k = 0 then 1 else 0)) → (∀ k : ℕ, V 0 k = (if k = 0 then 1 else 0)) → (∀ j k : ℕ, U (j + 1) k = (if 2 ^ (j + 1) < 3 ^ k then B U j k else 0)) → (∀ j k : ℕ, V (j + 1) k = (if 3 ^ k < 2 ^ (j + 1) then B V j k else 0)) → ∀ n b : ℕ, 0 < n → 8 * n * 2 ^ n ≤ b → ((Finset.Ico b (b + 2 ^ n)).filter (fun x => R x n)).card = ∑ k ∈ Finset.range (n + 1), ((if 3 ^ k < 4 * 2 ^ n then U n k else 0) + (if 2 ^ n ≤ 4 * 3 ^ k then V n k else 0)))
~~~

</details>

## escape-rotation-equality

**整块旋转下界取等的充要时钟条件**　等价定理　[L-collatz-escape-rotation-equality](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-escape-rotation-equality)

正整数上的 T 在偶数处取半，把奇数 y 送到 (3y+1)/2。给定整数 1≤k≤n，2ⁿ&lt;3ᵏ&lt;4·2ⁿ，b≥2n·2ⁿ。令 N 为区间 [b,b+2ⁿ) 中前 n 个输入恰有 k 个奇数、第 0 至 n 项互异且均不低于起点、末项至多为起点 4 倍的整数起点数。证明 nN 等于二项式系数 C(n,k) 当且仅当每对整数 1≤j&lt;n、0≤h≤j 若 2ʲ&lt;3ʰ，就有 3ʰ/2ʲ≥3ᵏ/2ⁿ。

<details><summary>English statement and starting points</summary>

On positive integers T halves even inputs and sends odd y to (3y+1)/2. Take integers 1≤k≤n with 2ⁿ&lt;3ᵏ&lt;4·2ⁿ and b≥2n·2ⁿ. Let N count integer starts in [b,b+2ⁿ) having k odd inputs among the first n, with terms 0 through n distinct and at least the start and the last at most four times the start. Prove that nN equals the binomial coefficient C(n,k) if and only if every pair of integers 1≤j&lt;n and 0≤h≤j with 2ʲ&lt;3ʰ satisfies 3ʰ/2ʲ≥3ᵏ/2ⁿ.

Whole block coding and the high start prefix test turn the count into a count of starting positions in cyclic words. A minimum prefix multiplier gives one good position. If the record condition fails, try joining good rotations of a shorter word and its complement after checking that the remaining weight fits the remaining length. Prove both implications, counting positions even for periodic words, or supply parameters and a complete block count that contradict them. This decides when the rotation lower bound is sharp. Failure alone would leave the lower bound intact.

</details>

**如何着手**　整块编码和高起点前缀判别把计数化成循环字起读位置。取前缀倍率最低处可得一个良位置。若纪录条件被破坏，试用较短字与补字各自的良旋转拼出有两个良位置的字，先核实补字奇重不超过其长度。证明须含充要两向，对周期字按位置计数。反例可给一组参数和完整起点计数。该条件决定何时旋转下界不能提高，失效只影响此取等判别，不能否定基本下界。

**纸面推导**

由整块编码和上行判别，N 数长 n、重 k 且所有非空前缀纯倍率大于 1 的良字。任意全长纯倍率大于 1 的字都有良旋转。确实，在含空前缀且不含全字的前缀中选倍率最小者，从其后起读。不绕末端的各倍率为较大倍率除以该最小值，因为不同前缀倍率相等将使正次 2 幂等于 3 幂。绕过末端时还乘上全字倍率，仍严格大于 1。逐个原字数其良起读位置，按指定位移逆旋可知总数恰为 nN。每个原字至少贡献 1，所以取等当且仅当每个字恰有一个良位置。

若出现两个良位置，沿圆周切成两段，各为良字非空前缀，倍率都大于 1。两段倍率之积为 R=3ᵏ/2ⁿ，所以任一段都违反所列纪录条件。反过来，若有 1<3ʰ/2ʲ<R，把余长和余重记为 d=n−j、v=k−h。由 3^v/2^d>1 得 v>0。若 v>d，则余倍率至少 3·(3/2)^d≥9/2，超过 R<4，矛盾。故可构造长度及奇重为 (j,h)、(d,v) 的两个字。分别取良旋转再拼接，两接缝起读均良，因为第一块完整倍率大于 1，第二块每个非空前缀倍率也大于 1。得一字至少贡献 2。即使两接缝给出相同字也计两个位置，故 nN 严格大于 C(n,k)。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let S : ℕ → ℕ → Prop := fun x n => ∀ i j : ℕ, i < j → j ≤ n → T^[i] x ≠ T^[j] x; let W : ℕ → ℕ → ℕ := fun x n => ((Finset.range n).filter (fun i => T^[i] x % 2 = 1)).card; let G : ℕ → ℕ → Prop := fun x n => S x n ∧ (∀ i : ℕ, i ≤ n → x ≤ T^[i] x) ∧ T^[n] x ≤ 4 * x; ∀ n k b : ℕ, 0 < n → k ≤ n → 2 ^ n < 3 ^ k → 3 ^ k < 4 * 2 ^ n → 2 * n * 2 ^ n ≤ b → (n * ((Finset.Ico b (b + 2 ^ n)).filter (fun x => G x n ∧ W x n = k)).card = n.choose k ↔ (∀ j h : ℕ, 0 < j → j < n → h ≤ j → 2 ^ j < 3 ^ h → 3 ^ k * 2 ^ j ≤ 3 ^ h * 2 ^ n)))
~~~

</details>

## escape-fork-short

**只检验一支走一步的会合就能控制所有简单段**　等价定理　[L-collatz-escape-fork-short](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-escape-fork-short)

正整数上的 T 在偶数处取半，把奇数 y 送到 (3y+1)/2。从正整数 x,y 分别走 i,j 步，i,j 为正整数。若每支含端点的各项互异，且两支末点相同、倒数第二项不同，称为双支会合。令 d 为两支奇输入数之差的绝对值。证明两个断言等价。第一，存在统一非负整数 D，使所有 j=1 的双支会合满足 d²⁰≤D max(x,y)。第二，存在统一非负整数 C，使从任意正整数 a 走 n≥0 步、含端点全部项互异时都有 n²⁰≤C max(a,Tⁿa)。

<details><summary>English statement and starting points</summary>

On positive integers T halves even inputs and sends odd y to (3y+1)/2. Start at positive integers x,y and take i,j steps respectively with i,j positive. Call this a fork if each path has distinct terms including its endpoints, the paths end together and their penultimate terms differ. Let d be the absolute difference of their odd input counts. Prove the equivalence of two assertions. First, some nonnegative integer D works for every fork with j=1 in d²⁰≤D max(x,y). Second, some nonnegative integer C gives n²⁰≤C max(a,Tⁿa) for every positive start a and every integer n≥0 with terms from index 0 through n all distinct.

Every odd step has an endpoint with a second, even predecessor. Extend a simple path by halving up to an odd step. If a repeat intervenes, separate the path to the first cycle entry and cut the cycle at the successor of its minimum. Give uniform constants in both directions and control total length using the odd count. A refutation must establish one side and disprove the other. Exceeding one fixed constant would not suffice. This isolates forks with a one step arm as a test for duration bounds. The equivalence leaves existence of the constants open.

</details>

**如何着手**　任意奇步的末点都另有偶前驱。从给定简单段的末项继续减半，直至能接一个奇步。若途中出现重复，先分离首次入圈前的部分，再从周内最低点的后继处切开一周。证明需给出两个方向的统一常数并由奇输入数控制总时长。反驳等价须证明一侧成立而另一侧失败，固定常数超限不足。它把时长问题集中到一种不要求巨大会合高度的双入口样本。等价本身未证明有这些常数。

**纸面推导**

对任一双支会合，两支不会在末点之前有公共项。若有，从该项起到末点的剩余长度必须相等，否则较长的一支上末点会重复。长度相同则两支倒数第二项相同，矛盾。

若已有简单段界，j=1 时末点 z=T(y)≤2y。第一支给 i²⁰≤2C max(x,y)，又 d≤i，故可取 D=2C。

反过来设有 D。给任意从 x 到 v 的简单段，M=max(x,v)。先处理末点 z≤2M、起点 a≤2M 的正长简单段，假设 z 有异于该段末步前驱的另一个正前驱 b。则 b≤2z≤4M。用 b 的一步合流，得该段奇输入数至多 1+(4DM)^(1/20)。记此上界为 L。

现在从 v 继续，作若干次减半直到奇数，再作一次奇步，途中一旦出现重复便停止。新增项均≤2M。若没有重复，末点 z 的前驱为奇数，另有前驱 2z，故整条延长段的奇输入数至多 L。若出现首次重复，记重复值 r，第一次出现日期为 a，第二次为 s。于是 r≤2M。若 a>0，首次到 r 的前驱和再到 r 的前驱必不同，否则重复更早出现。故到 a 的奇输入数也至多 L，a=0 时直接成立。

剩余 [a,s) 构成互异一周。取最低点 m≤r，必为奇数，因为偶步下降。令 z=T(m)。从 T(z) 沿这一周走到 z，共 s−a−1 步，是简单段，最后一步来自 m。没有正不动点，故此段非空。用 2z 的一步构成双支会合。此处 z≤2m≤4M，T(z) 和 2z 都至多 8M，故一周奇输入数至多 2+(8DM)^(1/20)，已计入删去的 z 那一步。因此无论哪种情形，原段奇输入数 K≤3+2(8DM)^(1/20)。

长度 n 的段满足 2ⁿv≤4^K x，故 n≤2K+log₂M。由 ln M≤20 M^(1/20) 和 M≥1，n≤(6+4(8D)^(1/20)+20/ln 2)M^(1/20)。取括号内常数的 20 次幂向上取整即得统一 C。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let S : ℕ → ℕ → Prop := fun x n => ∀ i j : ℕ, i < j → j ≤ n → T^[i] x ≠ T^[j] x; let W : ℕ → ℕ → ℕ := fun x n => ((Finset.range n).filter (fun i => T^[i] x % 2 = 1)).card; let F : ℕ → ℕ → ℕ → ℕ → Prop := fun x y i j => 0 < i ∧ 0 < j ∧ S x i ∧ S y j ∧ T^[i] x = T^[j] y ∧ T^[i - 1] x ≠ T^[j - 1] y; let d : ℕ → ℕ → ℕ → ℕ → ℕ := fun x y i j => (W x i - W y j) + (W y j - W x i); ((∃ D : ℕ, ∀ x y i : ℕ, 0 < x → 0 < y → F x y i 1 → d x y i 1 ^ 20 ≤ D * max x y) ↔ (∃ C : ℕ, ∀ x n : ℕ, 0 < x → S x n → n ^ 20 ≤ C * max x (T^[n] x))))
~~~

</details>

## escape-merge-deadlines

**有限族两两限时会合的公共末点及奇输入数差**　数学推导　[L-collatz-escape-merge-deadlines](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-escape-merge-deadlines)

正整数上的 T 在偶数处取半，把奇数 y 送到 (3y+1)/2。取非空有限自然数指标集，各有正整数起点 xᵢ 及非负整数期限 Hᵢ≤L，L 是非负整数。记 Wᵢ(a) 为前 a 个输入中的奇数个数。假设各轨道的第 0 至 3L 项互异，且任意两轨道 i,j 能分别在日期 0≤a≤Hᵢ、0≤b≤Hⱼ 到同一点。证明存在各自期限内的日期 tᵢ，使全体同到一点，至少一个 tᵢ 等于期限，且对任意上述会合都有 tᵢ−tⱼ=a−b 及 Wᵢ(tᵢ)−Wⱼ(tⱼ)=Wᵢ(a)−Wⱼ(b)。

<details><summary>English statement and starting points</summary>

On positive integers T halves even inputs and sends odd y to (3y+1)/2. Take a nonempty finite set of natural number indices with positive starts xᵢ and integer deadlines 0≤Hᵢ≤L for an integer L≥0. Let Wᵢ(a) count odd inputs in the first a steps. Assume terms 0 through 3L are distinct on each path and that every pair i,j can reach a common state on dates 0≤a≤Hᵢ and 0≤b≤Hⱼ respectively. Prove there are dates tᵢ within their deadlines at which all reach a common state, with at least one deadline attained. For every such pairwise meeting require tᵢ−tⱼ=a−b and Wᵢ(tᵢ)−Wⱼ(tⱼ)=Wᵢ(a)−Wⱼ(b).

Determinism synchronizes continuations after a meeting. Take the latest chosen pairwise meeting along one reference path, then advance L steps to an auxiliary endpoint. Compare arrival dates there with individual deadlines and shift back using the tightest constraint. Prove preservation of both signed differences, including zero deadlines, or give data satisfying distinctness through 3L but violating the conclusion. This supplies shared readings for several entries. Failure of a common meeting would still leave pairwise continuation valid.

</details>

**如何着手**　确定性保证会合后的两段同步延伸。先在一条轨道上取各对会合中最晚者，再多走 L 步得到辅助末点。检查每条轨道到辅助点的日期，找剩余期限最紧的一条，把公共日期移回各自许可的区间。证明要同时保留总步数差和奇输入数差，含零期限。反例须满足三倍范围内的互异性。它能把多入口的成对数据变成共享读数。若不能同时会合，单对的同步延伸仍成立。

**纸面推导**

选基准轨道 r。每条 i 与 r 各取一次限内会合，日期分别为 bᵢ、aᵢ。令 A=max aᵢ。基准轨道第 A+L 项是辅助末点，轨道 i 按日期 dᵢ=bᵢ+A+L−aᵢ 到达它，有 L≤dᵢ≤3L。任意两条轨道在期限内于 a,b 会合时，走到辅助末点的剩余长度 dᵢ−a、dⱼ−b 都非负，且必相等。若不同，较长者会在其第 3L 项以前或该项重复辅助末点。由确定性两段奇输入数也相同。

取 e 使 dₑ−Hₑ 最大，令 tᵢ=dᵢ−(dₑ−Hₑ)，则 tᵢ≤Hᵢ 且 tₑ=Hₑ。取 i 与 e 的任一限内会合 a,b，有 tᵢ=a+Hₑ−b≥a≥0，且两条轨道在 tᵢ、Hₑ 同到一处。这样得到一组共同日期。对其两两再用剩余长度与剩余奇输入数相等的结论，和原会合作差即得两个等式。若 L=0，辅助末点仍由共同起点给出。

作为应用，所有限内公共日期的奇读数向量彼此只差一个常量。若最大、最小读数为 P、Q，选整数中心使最大偏差最小，值为 ⌈(P−Q)/2⌉。两端给下界，取中点下整达到。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let S : ℕ → ℕ → Prop := fun x n => ∀ i j : ℕ, i < j → j ≤ n → T^[i] x ≠ T^[j] x; let W : ℕ → ℕ → ℕ := fun x n => ((Finset.range n).filter (fun i => T^[i] x % 2 = 1)).card; ∀ (I : Finset ℕ) (x H : ℕ → ℕ) (L : ℕ), I.Nonempty → (∀ i ∈ I, 0 < x i ∧ H i ≤ L ∧ S (x i) (3 * L)) → (∀ i ∈ I, ∀ j ∈ I, ∃ a b : ℕ, a ≤ H i ∧ b ≤ H j ∧ T^[a] (x i) = T^[b] (x j)) → ∃ e ∈ I, ∃ t : ℕ → ℕ, t e = H e ∧ (∀ i ∈ I, t i ≤ H i ∧ T^[t i] (x i) = T^[H e] (x e)) ∧ (∀ i ∈ I, ∀ j ∈ I, ∀ a b : ℕ, a ≤ H i → b ≤ H j → T^[a] (x i) = T^[b] (x j) → t i + b = t j + a ∧ W (x i) (t i) + W (x j) b = W (x j) (t j) + W (x i) a))
~~~

</details>

## escape-height-criterion

**非负对称配对核按单个高度判别一致可积性**　等价定理　[L-collatz-escape-height-criterion](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-escape-height-criterion)

每个非负整数 s 对应一个有限自然数集，带概率权 wᵢ、非负整数高度 Hᵢ 及逐项非负的实对称半正定矩阵 K。数据可随 s 变，要求 P(H≥N) 随 N 增大一致趋于零。置 Rᵢ=∑ⱼwⱼKᵢⱼ。对高度 h，置 Aᵢ(h)=∑\_{Hⱼ=h}wⱼKᵢⱼ 若 Hᵢ=h，否则为 0。非负量 X 一致可积指 ∑\_{Xᵢ&gt;B}wᵢXᵢ 随 B 增大对 s 一致趋零。证明 R 一致可积当且仅当每个固定 h 的 A(h) 一致可积且 ∑\_{Hᵢ,Hⱼ≥N}wᵢwⱼKᵢⱼ 随 N 增大对 s 一致趋零。

<details><summary>English statement and starting points</summary>

For every integer s≥0 take a finite set of natural numbers with probability weights wᵢ, integer heights Hᵢ≥0 and an entrywise nonnegative real symmetric positive semidefinite matrix K. All data may vary with s. Require P(H≥N) to tend to zero uniformly in s. Set Rᵢ=∑ⱼwⱼKᵢⱼ and let Aᵢ(h) equal ∑\_{Hⱼ=h}wⱼKᵢⱼ when Hᵢ=h and zero otherwise. Call nonnegative X uniformly integrable if ∑\_{Xᵢ&gt;B}wᵢXᵢ tends to zero uniformly in s as B increases. Prove that R is uniformly integrable if and only if A(h) is uniformly integrable for each fixed integer h≥0 and ∑\_{Hᵢ,Hⱼ≥N}wᵢwⱼKᵢⱼ tends to zero uniformly in s as N increases.

Same bin pairing gives a positive semidefinite kernel and any normalization can be absorbed into the matrix. First bound its quadratic form when both entries are restricted to a small probability event. Use positivity of the form to extend one entry to the full set. Show how single height bounds first give bounded total mass and then control cross terms. Prove both directions or construct an admissible sequence with different truth values. This reduces row tails to single heights and pairs of high entries. Asymmetric pairings need separate estimates.

</details>

**如何着手**　同箱配对给出一种半正定核，归一化常数可吸收到矩阵中。先把两列限制在同一个小概率事件内，估计所得二次型，再借半正定性把另一列扩到全体。要说明由各个高度的假设如何先取得总量有界，再统一控制跨高度项。请证明等价两向或构造满足全部矩阵和高度条件而两侧真值不同的序列。这样可把行尾估计缩减到单层和双高项，未经验证的非对称配对仍需另行估计。

**纸面推导**

对每个 s 暂略下标。定义 B(E,F)=∑_{i∈E,j∈F}wᵢwⱼKᵢⱼ，q(E)=√B(E,E)，全体记作 I。半正定性对权向量 w·1_E+t w·1_F 给出非负二次式，故 B(E,F)≤q(E)q(F)，也包含退化情形。于是 q 对不交并次可加，逐项非负性又给出单调性。

非负量 X 一致可积当且仅当期望一致有界且小概率事件上的积分一致趋零。从尾定义取一个截断 B，得期望至多 B 加尾积分，事件 E 上积分至多 B·P(E) 加尾积分。反之由 Markov 不等式得 P(X>B) 一致趋零，代入事件条件即可。

若 R 一致可积，0≤A(h)≤R，故各单层一致可积。令 J_N={H≥N}，则 q(J_N)²≤B(J_N,I)，后者是 R 在一致小概率事件上的积分，故一致趋零。

反过来先固定 N，使 q(J_N)≤1 对所有 s 成立。对每个 h<N，q({H=h})² 为 A(h) 的期望，一致有界。由次可加性得 q(I)≤C 统一成立，故 R 的期望也一致有界。再给任意 η>0，重选 N≥1 使 q(J_N)≤η/2。对任一事件 E，q(E∩{H=h})² 至多为 A(h) 在 E 上的积分。有限多个 h<N 的一致可积性使这些积分在同一充分小的概率门槛下均至多 (η/(2N))²。故 q(E)≤η。于是 R 在 E 上的积分 B(E,I)≤Cη，得所需一致可积性。

例如给每个 i 一个箱号 Zᵢ，Kᵢⱼ=1_{Zᵢ=Zⱼ}/a，a>0 可随 s 变化。二次型为每箱系数和的平方之和除以 a，双高项也就是高层箱质量平方和除以 a。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (∀ (I : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (H : ℕ → ℕ → ℕ) (K : ℕ → ℕ → ℕ → ℝ), (∀ s, (∀ i ∈ I s, 0 ≤ w s i) ∧ (∑ i ∈ I s, w s i) = 1) → (∀ s, ∀ i ∈ I s, ∀ j ∈ I s, 0 ≤ K s i j ∧ K s i j = K s j i) → (∀ s, ∀ u : ℕ → ℝ, 0 ≤ ∑ i ∈ I s, ∑ j ∈ I s, u i * K s i j * u j) → (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ s, (∑ i ∈ I s, if N ≤ H s i then w s i else 0) ≤ ε) → let R : ℕ → ℕ → ℝ := fun s i => ∑ j ∈ I s, w s j * K s i j; let A : ℕ → ℕ → ℕ → ℝ := fun h s i => if H s i = h then (∑ j ∈ I s, if H s j = h then w s j * K s i j else 0) else 0; let U : (ℕ → ℕ → ℝ) → Prop := fun X => ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧ ∀ s, (∑ i ∈ I s, if B < X s i then w s i * X s i else 0) ≤ ε; (U R ↔ ((∀ h : ℕ, U (A h)) ∧ (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ s, (∑ i ∈ I s, ∑ j ∈ I s, if N ≤ H s i ∧ N ≤ H s j then w s i * w s j * K s i j else 0) ≤ ε))))
~~~

</details>

## escape-far-constant

**按高度分组时远组配对的最小通用系数**　等价定理　[L-collatz-escape-far-constant](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-escape-far-constant)

固定正整数 r 和实数 C。任取非负整数 n,m 及 n 个 m 维实向量 v₀,…,vₙ₋₁，各坐标都非负。置 E 为所有 0≤i&lt;j&lt;n 且 j−i≥r 的内积 ⟨vᵢ,vⱼ⟩ 之和，每对仅计一次。证明欧氏范数不等式 ‖∑ᵢvᵢ‖²≤r∑ᵢ‖vᵢ‖²+CE 对所有这样的数据成立，当且仅当 C≥2r。空和为零。

<details><summary>English statement and starting points</summary>

Fix a positive integer r and a real number C. For any nonnegative integers n,m take n vectors v₀,…,vₙ₋₁ in real dimension m with all coordinates nonnegative. Let E sum the inner products ⟨vᵢ,vⱼ⟩ over 0≤i&lt;j&lt;n with j−i≥r, counting each pair once. Prove that the Euclidean norm inequality ‖∑ᵢvᵢ‖²≤r∑ᵢ‖vᵢ‖²+CE holds for all such data if and only if C≥2r. Empty sums are zero.

Phase grouping often provides a total cost for distant pairs. Bounding near pairs individually puts a coefficient of 2r−1 on the diagonal sum. Try adding separated groups by residue modulo r before combining the residue classes. To test sharpness use scalar data with just one distant pair and equal residue totals. Prove sufficiency and optimality or refute one implication. This can control squared masses in high layers. A failure would still leave direct pairwise bounds available. Counting ordered pairs would change the cost coefficient.

</details>

**如何着手**　相位分组时通常已知远组的总配对费用，其余相邻项若逐对放大，会把组内平方和的系数推到 2r−1。试按组号模 r 把互相隔开的组先加起来，再合并不同余类。下界可检查仅有一对远组、各余类总量相等的标量例。请证明充分性与最优性，或给出否定其中一向的证据。该界允许先分组估计高层平方和。若系数失效，逐对控制仍可使用。注意有序对计数会改变费用系数。

**纸面推导**

令 Vₐ 为所有下标与 a 模 r 同余的向量之和，0≤a<r。逐坐标 Cauchy 不等式给 ‖∑ᵢvᵢ‖²≤r∑ₐ‖Vₐ‖²。各同余类内任意不同下标相距至少 r，且不同组内积都非负，故 ∑ₐ‖Vₐ‖²≤∑ᵢ‖vᵢ‖²+2E。由 E≥0 得充分性。

取 n=r+1，m=1，首尾各取 1，其余各取 2。此时远组仅首尾一对，E=1，总和 2r，平方和 4r−2，故 4r²≤r(4r−2)+C 要求 C≥2r，r=1 同样成立。另取恰 r 个 1，E=0，可知组内系数 r 也不能减小。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (∀ (r : ℕ) (C : ℝ), 0 < r → (2 * (r : ℝ) ≤ C ↔ (∀ (n m : ℕ) (v : ℕ → ℕ → ℝ), (∀ i ∈ Finset.range n, ∀ z ∈ Finset.range m, 0 ≤ v i z) → let E : ℝ := ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if i + r ≤ j then (∑ z ∈ Finset.range m, v i z * v j z) else 0; (∑ z ∈ Finset.range m, (∑ i ∈ Finset.range n, v i z) ^ 2) ≤ (r : ℝ) * (∑ i ∈ Finset.range n, ∑ z ∈ Finset.range m, (v i z) ^ 2) + C * E)))
~~~

</details>

## escape-shift-pooling

**按到达箱合并平移质量的配对矩界**　数学推导　[L-collatz-escape-shift-pooling](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-escape-shift-pooling)

整数 d≥0，p≥2。以模 d+1 的余类为箱，给非负实数 f(z) 与平移集合 U。对每个 u∈U、每个箱 z 给实数 0≤hᵤ(z)≤f(z)。置 H(z)=∑ᵤhᵤ(z)，M=∑\_z H(z)，A=∑\_z H(z)f(z)^p，S=∑\_z f(z)^(p+1)，E=∑ᵤ∑\_z hᵤ(z)f(z+u)。平移和遍历 U，箱和遍历全部余类。证明 E^(p(p+1))≤M^(p²−1) |U|^p A S^p。允许 H(z)&gt;f(z)。

<details><summary>English statement and starting points</summary>

Take integers d≥0 and p≥2. Use residues modulo d+1 as bins with nonnegative real masses f(z) and a set U of shifts. For every u∈U and bin z take real 0≤hᵤ(z)≤f(z). Put H(z)=∑ᵤhᵤ(z), M=∑\_z H(z), A=∑\_z H(z)f(z)^p, S=∑\_z f(z)^(p+1) and E=∑ᵤ∑\_z hᵤ(z)f(z+u). Shift sums run over U and bin sums over all residues. Prove E^(p(p+1))≤M^(p²−1) |U|^p A S^p. The total H(z) may exceed f(z).

Adding separate shift estimates can be costly. Regroup by destination and use Hölder to control the moment of order p+1 of the incoming masses before pairing with the original bins. Cover empty sets and replicated masses or supply a complete violating table. When each portion chooses only one shift, H≤f and the number of shifts costs only a power 1/(p+1). Using the full mass for every shift increases both M and A. The estimate helps with grouped phase differences and does not directly control self pairing after arbitrary individual shifts.

</details>

**如何着手**　逐平移估计再相加会多付平移数。先把所有质量按到达箱重排，用 Hölder 控制到达质量的 p+1 次矩，再与原箱配对。交付须覆盖空集和质量复制，或给完整有限表使不等式失败。若每份质量只选一个平移，则 H≤f，平移数只付 1/(p+1) 次幂。若每个平移都拿全量，M 和 A 会同时增大。该界可用于相位短差分组，不能自动控制任意逐点平移后的自配对。

**纸面推导**

令 L=|U|，g(y)=∑ᵤ hᵤ(y−u)。于是 ∑g=M，E=∑g(y)f(y)。空 U 或 M=0 时直接成立。对每个 y 用有限幂均值不等式，再交换求和并按平移换元，得 ∑g^(p+1)≤L^p∑ᵤ∑_z hᵤ(z)^(p+1)≤L^p A。加权 Hölder 给 E^p≤M^(p−1)∑g(y)f(y)^p。后一个和的 p+1 次幂至多 (∑g^(p+1))S^p，再代回即得。

若 H≤f，则 A≤S，故 E≤M^(1−1/p)L^(1/(p+1)) S^(1/p)。这个 L 的指数在独占质量模型中不可降低。取正整数 t，L=t^(p+1)，模 L+1，令 f(0)=t，其余箱各为 1。对每个非零箱 z，仅把 1 交给平移 −z，全部送到 0。此时 M=A=L，S=2L，E=Lt，故 E/(M^(1−1/p)S^(1/p))=L^(1/(p+1))/2^(1/p)。一般情形若 f 恒为 1，各 u 均取 hᵤ=f，则主不等式取等。

应用到圆周上等分的 N 箱时，若 θⱼ−θᵢ 与 δ 的圆距离≤r/N，r 为非负整数，则箱差只能是 ⌊Nδ⌋−r 至 ⌊Nδ⌋+r+1 中的余类。确实，Nθⱼ=Nθᵢ+Nδ+mN+e，m 为整数，|e|≤r，两个小数部分之和在 [0,2) 内。可按每个首原子准许的不同箱差逐份加入 hᵤ，重复准许时 M 与 A 必须如实累计。若改为各原子自由平移后与平移后的表自配对，则 N 个各重 1/N 的原子在不同箱中可全部移到箱 0，原 S=N^(−p)，新自配对质量却为 1。

**有限多平移（escape-phase-charges）。** 若首原子限于总质量 $W$ 的子集，箱质量为 $f_A\le f$，给每个允许的箱差 $u\in U$ 都取 $h_u=f_A$。此时 $M=|U|W$ 且 $A\le |U|S$，代入得 $E^p\le |U|^pW^{p-1}S$。若另要求两原子平移后的箱号相同，且位移差在 $U$ 中，原箱差必在 $U$ 中，所以该配对总重也满足此界。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (∀ d p : ℕ, 2 ≤ p → ∀ (U : Finset (ZMod (d + 1))) (f : ZMod (d + 1) → ℝ) (h : ZMod (d + 1) → ZMod (d + 1) → ℝ), (∀ z, 0 ≤ f z) → (∀ u ∈ U, ∀ z, 0 ≤ h u z ∧ h u z ≤ f z) → let H : ZMod (d + 1) → ℝ := fun z => ∑ u ∈ U, h u z; let M : ℝ := ∑ z, H z; let A : ℝ := ∑ z, H z * (f z) ^ p; let S : ℝ := ∑ z, (f z) ^ (p + 1); let E : ℝ := ∑ u ∈ U, ∑ z, h u z * f (z + u); E ^ (p * (p + 1)) ≤ M ^ (p ^ 2 - 1) * (U.card : ℝ) ^ p * A * S ^ p)
~~~

</details>
