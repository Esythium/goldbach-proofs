# 奇弧的重放与整数分离

[全辑索引](../README.md) · [奇弧上的低点、重放和预测](arc.md)

本页列出数学题面和研究提示。折叠的 Lean 部分是需要证明的命题类型。条件定理只证明显式前提下的结论。

- [二值窗口中四种有向邻对分别有正频率](#arc-binary-pairs)　数学推导
- [一个给定谷的双侧重放等差类](#arc-mixed-replay)　等价定理
- [固定三进余类的异常费用分层](#arc-branch-collision)　数学推导
- [异常落点互异给出阶乘费用](#arc-ceiling-count)　数学推导
- [严格降支的窄区间检验](#arc-short-drop)　开放问题 · 真值未定
- [指定异常编号后低末点容量精确取满](#arc-index-saturation)　数学推导
- [联动改变赋值后能否重返原末点](#arc-linked-edits)　等价定理
- [一次同余判定给定谷能否重放多段](#arc-repeated-run)　等价定理
- [两条奇弧失配前后的共同乘积因子](#arc-gap-products)　数学推导
- [至多两处循环失配迫使整周时钟指数接近](#arc-shift-clock)　数学推导

奇弧用正奇点 x₀,…,xₙ 表示，满足 2^aᵢ xᵢ₊₁=3xᵢ+1，i 从 0 到 n−1。输出的奇性保证 aᵢ 是精确除二次数。点是否互异由每题单独规定。空字和为 0，空积为 1。赋值字是这些 aᵢ 按时间顺序排列得到的序列。

基本差分式如下。两条弧在连续 r 步上的赋值字相同，赋值和为 L。按同样顺序取两条弧在这段开头与结尾的有号差 u、v，得到 2^L v=3^r u。由于两差均为偶数，u 被 2^(L+1) 整除，v 被 2·3^r 整除。各题在此式上分别处理反向恢复、前向重放及真正发生失配时的额外费用。

以下推导为普通数学论证。构造不同弧上的整数路径，并不保证这些路径能够拼成一个周期。只限制有限弧的结果也没有给全部周期点的统一上界。

### 末点余类与异常编号（arc-branch-decoding）

取任意整数 n≥0 和两条 n 步正奇路径。每步满足 2^a x后=3x前+1，赋值 a 为正整数。把赋值 2b+1 与 2b+2 都记为编号 b，其中 b≥0。假定两条路径在每个相应位置的编号相同。不要求路径内部或两条路径间点互异。证明两条路径的完整赋值字相同，当且仅当两条路径的末点模 3ⁿ 同余。末点没有高度限制。

同字时末点差乘 2 的赋值总和次幂等于首差乘 3ⁿ，故有该同余。反向对 n 归纳，零步无需核对。否则末点 z 满足 2^a z≡1 模 3，所以 z 在模 3 下非零且唯一决定 a 的奇偶。末点同余及相同编号使两末步的 a 相等。于是两前驱之差为末点差乘 2^a/3，仍被 3^(n−1) 整除，缩短两条路径后用归纳假设。

## arc-binary-pairs

**二值窗口中四种有向邻对分别有正频率**　数学推导　[L-collatz-arc-binary-pairs](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-arc-binary-pairs)

取整数 n≥128、K≥1，满足 2·3^(n−1)≤K²&lt;2·3ⁿ。K+n 个互异正奇点都不超过 K²，相邻点满足 2^a x后=3x前+1，a 为正整数。K 个连续 n 步窗中，所有赋值均≤2 的窗组成 S。若至少半数窗在 S 中，证明对任意 u,v∈{1,2}，相邻赋值 u,v 在 S 内各窗的出现次数总和严格大于 n|S|/100。只计同窗内相邻两步，允许重叠，每窗分别计数。

<details><summary>English statement and starting points</summary>

Take integers n≥128 and K≥1 with 2·3^(n−1)≤K²&lt;2·3ⁿ. The K+n distinct positive odd points are at most K². Each edge satisfies 2^a x\_next=3x\_current+1 with positive integral a. Among the K consecutive n-step windows let S consist of those with every exponent at most 2. If at least half the windows are in S, prove that for each u,v in {1,2}, the total number of adjacent occurrences of u,v within these windows strictly exceeds n|S|/100. Count overlaps and count separately in each window.

The equal word endpoint bound separates the binary words. For one ordered pair at a time give its edge weight 1/8 in a two-state matrix and find a positive vector controlling the matrix powers. Cover both repeated and mixed letters and retain the constants at n=128. A counterexample must come from a genuine path with the given height and distinctness. A bound for total prediction error alone does not test rarity of each particular pair.

</details>

**如何着手**　同字终点分离保证这些二值窗的赋值字互异。先固定一个有向邻对，在两状态转移矩阵中把这条边的权换成 1/8，寻找能压住矩阵乘法的正向量。完整结论要同时包括相同字母和不同字母的邻对，还要追踪 n=128 的常数。反例必须来自满足高度和互异条件的整数弧。仅证总预测错误多，仍会漏掉某个特定邻对稀少的情形。

**纸面推导**

两窗若同字，终点差被 2·3ⁿ 整除，而两点都在 [1,K²] 中，只能相等，故按互异性只能同窗。按 u、另一个字母的顺序写矩阵 M，四项原为 1，只将 uv 项改为 1/8。取 h=(2/3,1)ᵀ，两种 v 都给 Mh≤(5/3)h，逐项比较即可。每个二值字每出现一次 uv 就乘 1/8，全部字的权和为 𝟙ᵀM^(n−1)𝟙。用 𝟙≤3h/2 和矩阵非负性，此和≤(5/2)(5/3)^(n−1)。
设 s=|S|≥K/2，D 为该对的总出现次数。由算术几何平均得 s·2^(−3D/s)≤(5/2)(5/3)^n。若 D≤ns/100，则 3^(n/2)/√6≤K/2≤s≤(5/2)(5/3)^n·2^(3n/100)。这不可能，因 [(5/2)(5/3)^128]^100 2^384 6^50<3^6400 且 (5/3)^100·2³<3^50。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let path := fun (d : ℕ) (x a : ℕ → ℕ) =>
      0 < d ∧ Set.InjOn x (Set.Iic d) ∧
      (∀ i ≤ d, x i % 2 = 1) ∧
      (∀ i < d, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    ∀ (K n : ℕ) (x a : ℕ → ℕ),
      128 ≤ n → 2 * 3 ^ (n - 1) ≤ K ^ 2 → K ^ 2 < 2 * 3 ^ n →
      path (K + n - 1) x a → (∀ t < K + n, x t ≤ K ^ 2) →
      let S := (Finset.range K).filter fun i => ∀ j < n, a (i + j) ≤ 2;
      K ≤ 2 * S.card → ∀ u v : ℕ, 1 ≤ u → u ≤ 2 → 1 ≤ v → v ≤ 2 →
      let hits := fun i => ((Finset.range (n - 1)).filter fun j =>
        a (i + j) = u ∧ a (i + j + 1) = v).card;
      n * S.card < 100 * (∑ i ∈ S, hits i))
~~~

</details>

## arc-mixed-replay

**一个给定谷的双侧重放等差类**　等价定理　[L-collatz-arc-mixed-replay](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-arc-mixed-replay)

取 n≥0，正奇数 x₀,…,xₙ 满足 2^aᵢ xᵢ₊₁=3xᵢ+1，其中 i&lt;n，赋值 aᵢ 为正整数。取任意 0≤r≤n，令 L 为自下标 r 起的 n−r 个赋值之和。证明对于每个整数 z≥xᵣ，存在另一条具有完全相同赋值字、在第 r 步取值 z 的正奇路径，当且仅当 2^(L+1)·3^r 整除 z−xᵣ。路径允许重复，重放时也可沿用原路径。

<details><summary>English statement and starting points</summary>

Let n≥0 and let positive odd x₀,…,xₙ satisfy 2^aᵢ xᵢ₊₁=3xᵢ+1 for i&lt;n with positive integral exponents. For 0≤r≤n let L be the sum of the last n−r exponents. For every integer z≥xᵣ, prove that a positive odd path with exactly the same exponent word and value z at time r exists if and only if z−xᵣ is divisible by 2^(L+1)·3^r. Repeated points are allowed and the replay may be the original path.

Matching exponents propagate a difference by 3/2^a. Extract the power of three from the past and the power of two from the future, counting the shared factor two only once. In the converse construct every intermediate positive odd value. Check r=0, r=n and z=xᵣ first. The equivalence permits enumeration at a valley with specified history on both sides. Merely testing divisibility at the endpoints or dropping oddness would not refute replay.

</details>

**如何着手**　相同赋值使两条路径的差按 3/2^a 传递。先在切口左侧提取三的幂，在右侧提取二的幂，注意两侧共有的因子 2 只能计一次。逆向必须实际造出每个中间正奇点。可先检验 r=0、r=n 和 z=xᵣ。完整等价式可直接枚举有指定前后历史的谷。少了奇性或只检验两端整除的实例不能反驳重放命题。

**纸面推导**

两条同字路径相减，在切口处的差须被 2·3^r 及 2^(L+1) 同时整除，取最小公倍数即得必要性。反过来，写 z−xᵣ=2^(L+1)3^r t，t≥0。令 Sᵢ 为第 i 步起至末步的赋值和，在每个点加上 2^(Sᵢ+1)3^i t。这是非负偶数，且该增量在下一步恰乘 3/2^aᵢ，所以新路径满足全部边等式。切口处增量准确。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let seg := fun (n : ℕ) (x a : ℕ → ℕ) =>
      (∀ i ≤ n, x i % 2 = 1) ∧
      (∀ i < n, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    ∀ (n r : ℕ) (x a : ℕ → ℕ), r ≤ n → seg n x a →
      let L := ∑ j ∈ Finset.range (n - r), a (r + j);
      ∀ z : ℕ, x r ≤ z →
        ((∃ y : ℕ → ℕ, seg n y a ∧ y r = z) ↔
         (2 ^ (L + 1) * 3 ^ r ∣ z - x r)))
~~~

</details>

## arc-branch-collision

**固定三进余类的异常费用分层**　数学推导　[L-collatz-arc-branch-collision](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-arc-branch-collision)

取非负整数 n,k,b,m 和 k 条 n 步正奇路径，每步都满足 2^a x后=3x前+1，赋值 a 为正整数。起点互异且都在 [m,m+2^(n+1)) 内。各路径末点模 3ⁿ 彼此同余，允许末点相等。把每步的 ⌊(a−1)/2⌋ 沿单条路径求和，假定每条路径的和都≤b。证明 k 不超过二项式系数 C(n+b,b)。不限制中间点。

<details><summary>English statement and starting points</summary>

Take nonnegative integers n,k,b,m and k positive odd paths of n steps, each satisfying 2^a x\_next=3x\_current+1 with positive integral exponents. Distinct starts all lie in [m,m+2^(n+1)). Endpoints are pairwise congruent modulo 3ⁿ and may coincide. On each path the sum of ⌊(a−1)/2⌋ is at most b. Prove k≤C(n+b,b), where C is the binomial coefficient. Intermediate points are unrestricted.

Map a path to its nonnegative indices. Equal indices and the terminal residue recover the entire word, but the starting interval is needed for injectivity. Check b=0 first, then count after adding a slack coordinate. Starts differing by exactly the length of the interval cannot both belong to that half-open interval. The result bounds the capacity of one terminal residue class among short-range starts. It does not address paths of unrestricted index cost.

</details>

**如何着手**　把每条路径映到一列非负编号。相同编号结合末点余类可以反推完整赋值字，但还须利用起点区间才能保证单射。可先试 b=0，再加入松弛坐标计数。若令两条路径起点之差恰为区间长度，就不能同时放进题定半开区间。结论给出同一末点余类在短起点区间里的容量，对没有编号费用限制的路径不作推断。

**纸面推导**

若两条路径的编号向量相同，则相同末点余类逐次决定末步的赋值奇偶。与对应编号合用可求得相同的末步赋值，并将模深减 1 继续回推，得到相同的完整字。于是起点差被 2^(1+∑a) 整除。因 ∑a≥n，区间长 2^(n+1) 且半开，起点必相同，所以路径编号向量在所给族上单射。对于总和≤b 的 n 个编号，补最后一项为 b 减其和，得到长度 n+1、总和 b 的非负向量。用 b 个相同对象和 n 个隔板计数，方案数正为 C(n+b,b)。n=0 时同样成立。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let seg := fun (n : ℕ) (x a : ℕ → ℕ) =>
      (∀ i ≤ n, x i % 2 = 1) ∧
      (∀ i < n, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    ∀ (n k b m : ℕ) (x a : ℕ → ℕ → ℕ),
      (∀ i < k, seg n (x i) (a i) ∧ m ≤ x i 0 ∧ x i 0 < m + 2 ^ (n + 1) ∧
        (∑ j ∈ Finset.range n, (a i j - 1) / 2) ≤ b) →
      Set.InjOn (fun i => x i 0) (Set.Iio k) →
      (∀ i < k, ∀ l < k, x i n % (3 ^ n) = x l n % (3 ^ n)) →
      k ≤ Nat.choose (n + b) b)
~~~

</details>

## arc-ceiling-count

**异常落点互异给出阶乘费用**　数学推导　[L-collatz-arc-ceiling-count](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-arc-ceiling-count)

取整数 K≥1 及 K+1 个互异正奇点 x₀,…,x\_K，都在 [m,M] 内，m,M 为非负整数。相邻点满足 2^aᵢ xᵢ₊₁=3xᵢ+1，赋值 aᵢ 为正整数。K 条边中赋值≥3 的有 b 条，总超额 E=∑max(aᵢ−2,0)。证明 4^b·2^E·∏\_{0≤j&lt;b}(m+2j)≤∏\_{0≤j&lt;b}(3(M−2j)+1)。b=0 时取空积 1。

<details><summary>English statement and starting points</summary>

Take K≥1 edges between K+1 distinct positive odd points in [m,M] with nonnegative integer bounds m,M. The edges satisfy 2^aᵢ xᵢ₊₁=3xᵢ+1 with positive integral aᵢ. Let b count exponents at least 3 and let E sum max(aᵢ−2,0). Prove 4^b·2^E·∏\_{0≤j&lt;b}(m+2j)≤∏\_{0≤j&lt;b}(3(M−2j)+1). For b=0 both products are one.

The earlier excess estimate used the same extremes at every edge. Multiply only the exceptional edge identities and order their inputs and outputs separately. Check the odd spacing within each group even for consecutive exceptions, for example 13→5→1. The product must hold for bounds that need not be attained. Repeated points would invalidate the spacing argument and do not give a counterexample. This supplies a cost test in narrow height bands.

</details>

**如何着手**　既有超额上界逐条用同一极值代替。这里先只乘异常边等式，再把出发点和落点分别排序。即使相邻两步都异常，也要说明各组内部的奇数间距。可先用 13→5→1 检查 b=2 的重叠。须交付不要求 m、M 取到的积式，若只知道每个点的范围而允许重复，则不能直接用排序后的逐项界。此式适合对窄高度段做总费用筛选。

**纸面推导**

设 I={i<K:aᵢ≥3}。乘边等式得 4^b·2^E∏_{i∈I}xᵢ₊₁=∏_{i∈I}(3xᵢ+1)。将落点从小到大排序，因它们是互异奇数，从 0 起的第 j 个至少为 m+2j。将出发点从大到小排序，则第 j 个至多 M−2j，且 M≥2j+1 保证自然数减法无截断。两个集合可以相交，排序只在各自集合内进行。逐项代入即得。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let path := fun (d : ℕ) (x a : ℕ → ℕ) =>
      0 < d ∧ Set.InjOn x (Set.Iic d) ∧
      (∀ i ≤ d, x i % 2 = 1) ∧
      (∀ i < d, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    ∀ (K m M : ℕ) (x a : ℕ → ℕ), 1 ≤ K →
      path K x a → (∀ i ≤ K, m ≤ x i ∧ x i ≤ M) →
      let b := ((Finset.range K).filter fun j => 3 ≤ a j).card;
      let E := ∑ i ∈ Finset.range K, (a i - 2);
      4 ^ b * 2 ^ E * (∏ j ∈ Finset.range b, (m + 2 * j)) ≤
        ∏ j ∈ Finset.range b, (3 * (M - 2 * j) + 1))
~~~

</details>

## arc-short-drop

**严格降支的窄区间检验**　开放问题 · 真值未定　[L-collatz-arc-short-drop](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-arc-short-drop)

开放问题，真值未知。是否存在自然数 Y，使下列结论对所有整数 d≥1 都成立？取正奇路径 x₀,…,x\_d 满足 2^aᵢ xᵢ₊₁=3xᵢ+1，赋值为正整数。首点 v=x₀，末点 y=x\_d≥Y 严格小于全部此前点，且 4v+1≤5y。要求 4v+1,x₁,…,x\_d 两两不同。是否总有 3yd≤3y(v−y)+vd？反驳需要末点无界的合格违例。

<details><summary>English statement and starting points</summary>

Open problem of unknown truth. Does there exist a natural Y such that the following holds for every integer d≥1? Take a positive odd path x₀,…,x\_d satisfying 2^aᵢ xᵢ₊₁=3xᵢ+1 for positive integral exponents. Write v=x₀ and y=x\_d. Assume y≥Y is strictly below all previous points, 4v+1≤5y, and the values 4v+1,x₁,…,x\_d are pairwise distinct. Must 3yd≤3y(v−y)+vd? A disproof needs failures with unbounded y.

Open problem of unknown truth. Replace the start by 4v+1 and increase the first exponent by two. Apply the shortened first step product estimate in the strip 0&lt;v−y&lt;2d/3. Three failures with v≤5,000,000 rule out Y=1. A uniform threshold would handle part of the strict descent case only. Exact returns and the other drops remain. Genuine failures with unbounded final points would refute the uniform estimate assumed in arc-lift-finiteness without disproving boundedness of all positive periodic points.

</details>

**如何着手**　开放问题，真值未知。先将起点换成 4v+1，首步赋值加 2，用缩短首步的乘积估计筛查 0&lt;v−y&lt;2d/3。起点 v≤500 万的检查发现三条违例，故不能取 Y=1。一致阈值只排除严格下降中的一部分，仍须处理原值回返和其余降幅。若构造末点无界的真实违例族，就推翻arc-lift-finiteness 前提中的一致估计，但不能由此否定正周期点有界。

**已知切入点与缺口**

开放，真值未知。换首点为 4v+1，首步赋值加 2，设新总赋值为 A。于是 E=y·2^A/(4·3^d)=v∏_{i<d}(1+1/(3xᵢ))。把内点从小到大排序，第 j 个至少 y+2j，j 从 1 起。首因子≤1+1/(3y)，每次再乘一项时增量≤(1+j/(3y))/(3(y+2j))≤1/(3y)，故 E≤v(1+d/(3y))。若本题不等式失败，则 E<y+d，且 0<v−y<2d/3。仅此方向成立，排空该区间中的违例不足以证明整条开弧估计。
逐个枚举 v≤500 万的正奇起点，至重复、遇 4v+1 或 5x<4v+1 停下。此后不可能再有合格严格新低。共查 309399 个合格新低，违例 (v,y,d) 为 (27,23,37)、(63,61,34)、(71,61,32)。无统一阈值证明。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let seg := fun (n : ℕ) (x a : ℕ → ℕ) =>
      (∀ i ≤ n, x i % 2 = 1) ∧
      (∀ i < n, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    ∃ Y : ℕ, ∀ (d : ℕ) (x a : ℕ → ℕ), 0 < d → seg d x a →
      let v := x 0;
      let y := x d;
      Y ≤ y → (∀ i < d, y < x i) → 4 * v + 1 ≤ 5 * y →
      Set.InjOn (fun i => if i = 0 then 4 * v + 1 else x i) (Set.Iic d) →
      3 * y * d ≤ 3 * y * (v - y) + v * d)
~~~

</details>

## arc-index-saturation

**指定异常编号后低末点容量精确取满**　数学推导　[L-collatz-arc-index-saturation](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-arc-index-saturation)

给出任意整数 n≥0 及 n 个非负整数 b₀,…,bₙ₋₁。考虑正奇数路径 x₀,…,xₙ，在每步 i&lt;n 都满足 2^aᵢ xᵢ₊₁=3xᵢ+1，且 aᵢ 只能为 2bᵢ+1 或 2bᵢ+2。证明区间 1≤z&lt;2·3ⁿ 中，恰有 2ⁿ 个不同整数 z 能作这种路径的末点。每个末点可另选路径，不要求路径内各点互异，也不对起点或中间点设高度限制。

<details><summary>English statement and starting points</summary>

Fix any n≥0 and n nonnegative integers b₀,…,bₙ₋₁. Consider positive odd paths x₀,…,xₙ with 2^aᵢ xᵢ₊₁=3xᵢ+1, where aᵢ is either 2bᵢ+1 or 2bᵢ+2. Prove that exactly 2ⁿ distinct integers z in 1≤z&lt;2·3ⁿ can occur as endpoints. Each endpoint may use its own path. Repetitions within a path are allowed and earlier values have no height restriction.

Eliminate the intermediate points for one fixed exponent word and solve for its terminal residue modulo 3ⁿ. Show that the odd representative in the small interval lifts all the way back to positive odd points. Counting residue classes alone is insufficient. Recover the word from the indices and endpoint to test collisions. Any claimed collision must respect all given indices. The result shows that even many nonzero indices need not lower capacity across independent paths. It says nothing about simultaneous realization on one orbit.

</details>

**如何着手**　先固定所有赋值，消去中间点，在模 3ⁿ 下反解末点。关键是证明这个小区间里的奇代表可以一直反推成正奇路径，不能只数同余类。再按编号与末点联合恢复原字。若两字确有同一末点，需同时核对它们的编号逐位相等。达到上限说明仅掌握末点高度和指定编号时，不能靠增加非零编号进一步降低末点容量。它不意味着单条轨道能把所有这些字都走到。

**纸面推导**

每个位置两个不同选择，故有 2ⁿ 个赋值字。固定其中一字，设 Sⱼ 为前 j 个赋值的和，B₀=0，Bⱼ₊₁=3Bⱼ+2^Sⱼ。任一实现须有 2^Sₙ z=3ⁿ x₀+Bₙ，因而 z 模 3ⁿ 唯一。区间 [0,2·3ⁿ) 内该余类恰有两个代表，相差 3ⁿ，其中恰有一个奇数，因此严格为正。
从这个代表反推。若 zⱼ 已满足 2^Sⱼ zⱼ≡Bⱼ 模 3^j，j>0，对 3 取模再消去 2^Sⱼ₋₁，得 2^aⱼ₋₁ zⱼ≡1 模 3。于是 zⱼ₋₁=(2^aⱼ₋₁ zⱼ−1)/3 是正奇整数，因为分子是正奇数且能整除。代回并约去 3 便得到下一层同余。如此一直推回起点。不同赋值字不可能同末点，因为末点逐步模 3 给出末步赋值的奇偶，与指定编号合用即可逐步唯一复原（见本篇开头的末点恢复引理）。n=0 时代表为 1。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let seg := fun (n : ℕ) (x a : ℕ → ℕ) =>
      (∀ i ≤ n, x i % 2 = 1) ∧
      (∀ i < n, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    ∀ (n : ℕ) (b : ℕ → ℕ),
      let valid := fun z : ℕ =>
        ∃ x a : ℕ → ℕ, seg n x a ∧ x n = z ∧
          ∀ i < n, (a i - 1) / 2 = b i;
      ((Finset.range (2 * 3 ^ n)).filter valid).card = 2 ^ n)
~~~

</details>

## arc-linked-edits

**联动改变赋值后能否重返原末点**　等价定理　[L-collatz-arc-linked-edits](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-arc-linked-edits)

给定 n 步正奇路径 x₀,…,xₙ，满足 2^aᵢ xᵢ₊₁=3xᵢ+1，aᵢ 是正整数，下标从 0 开始。另给 n 个正整数 bᵢ，设 s&lt;n 是两字最后一个不同的位置。令 c=|aₛ−bₛ|，假设每个 i&lt;s 都有 c 整除 |aᵢ−bᵢ|。证明存在以原 xₙ 为末点且赋值字恰为 b 的正奇路径，当且仅当 2·3^s 整除 c。允许更换起点，路径可重复。

<details><summary>English statement and starting points</summary>

Take a positive odd path x₀,…,xₙ with 2^aᵢ xᵢ₊₁=3xᵢ+1 and positive integral exponents indexed from zero. For another word b of n positive exponents, let s&lt;n be the last position of disagreement. Suppose c=|aₛ−bₛ| divides |aᵢ−bᵢ| for every i&lt;s. Prove that a positive odd path with the new word b and the same endpoint xₙ exists if and only if 2·3^s divides c. Its start may change and points may repeat.

Test a swap at any two positions. The paths 483→725→17 and 469→11→17 exchange 1 and 7 at indices 0 and 1. Write the edge errors of the proposed word along the given path and compare powers of three at the last edit and earlier edits. Prove sufficiency for the specified endpoint, not merely for some common endpoint. A disproof must respect all the divisibility conditions on earlier changes. This tests proposed rearrangements of halvings into a common valley.

</details>

**如何着手**　先试交换任意两处不同赋值。例如 483→725→17 和 469→11→17 在下标 0、1 交换了 1 和 7。再沿原路径逐边写出改字后的方程误差，比较末次改动与更早项的三进赋值。必须证明对给定末点的充分性，不能只构造某个共同末点。反例须满足全部较早差值的倍数条件。该判据能检验用重新分配除二步接入同一谷的构造。

**纸面推导**

记 Sⱼ=∑_{i<j}bᵢ，B=∑_{j<n}3^(n−1−j)2^Sⱼ。对任一正奇末点 z，能按 b 反推 n 步的充要条件是 2^Sₙ z≡B 模 3ⁿ。必要性来自合成。反向时先模 3 取出 2^bₙ₋₁ z≡1，反推 (2^bₙ₋₁ z−1)/3 是正奇整数，再约去公因子 3 继续归纳。
在原来的边上写 2^bᵢ xᵢ₊₁−3xᵢ−1=(2^bᵢ−2^aᵢ)xᵢ₊₁。乘 2^Sᵢ 3^(n−1−i) 相加得
2^Sₙ xₙ−B−3ⁿx₀=∑_{i≤s}2^Sᵢ 3^(n−1−i)(2^bᵢ−2^aᵢ)xᵢ₊₁。
所有 xᵢ₊₁ 都与 3 互素。设 e 为 2^c−1 的三进赋值，末项恰含 n−1−s+e 个 3。较早的非零项中 2^|bᵢ−aᵢ|−1 被 2^c−1 整除，故至少多一个 3。总和被 3ⁿ 整除当且仅当 e≥s+1。
奇 c 给 e=0。偶 c=2t 时写 t=3^j u 且 3 不整除 u。由二项展开，4^u−1 恰含一个 3。若 w≡1 模 3，则 w²+w+1 恰含一个 3，故每次立方多一个 3。于是 e=j+1。合并得 2·3^s 整除 c 的判据。作为边界，1→1→1 的赋值 2,2 换为 1,4 可由 3→5→1 实现，此时较早差 1 不是末差 2 的倍数。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let seg := fun (n : ℕ) (x a : ℕ → ℕ) =>
      (∀ i ≤ n, x i % 2 = 1) ∧
      (∀ i < n, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    ∀ (n s : ℕ) (x a b : ℕ → ℕ), seg n x a → s < n →
      (∀ i < n, 0 < b i) → (∀ i < n, s < i → a i = b i) →
      let c := Nat.dist (a s) (b s);
      0 < c → (∀ i < s, c ∣ Nat.dist (a i) (b i)) →
      ((∃ y : ℕ → ℕ, seg n y b ∧ y n = x n) ↔ (2 * 3 ^ s ∣ c)))
~~~

</details>

## arc-repeated-run

**一次同余判定给定谷能否重放多段**　等价定理　[L-collatz-arc-repeated-run](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-arc-repeated-run)

给定正整数 d,u,v 和正整数 q≡3 模 4。正奇步满足 2^a x后=3x前+1。要求从 q 开始，连续 d 次重复同一段，每段先 u 步赋值 1，再 v 步赋值 2，且每段结束时均为 3 模 4。不要求各点互异。记 R=u+v，L=u+2v，D=3^v(3^u−2^u)+2^u(4^v−3^v)。证明存在这样的路径当且仅当 3^R q+D 与 2^L q 模 2^(dL+2) 同余。

<details><summary>English statement and starting points</summary>

Fix positive integers d,u,v and q with q≡3 modulo 4. An odd step satisfies 2^a x\_next=3x\_current+1 on positive odd points. Starting at q repeat a block of u exponents 1 followed by v exponents 2 exactly d times, requiring the end of each block to be 3 modulo 4. Points need not be distinct. Write R=u+v, L=u+2v and D=3^v(3^u−2^u)+2^u(4^v−3^v). Prove that this path exists if and only if 3^R q+D and 2^L q are congruent modulo 2^(dL+2).

The two telescoping relations for one block give an affine endpoint rule. Track powers of two in successive changes of the valley value. In the reverse direction construct all positive odd points and check the last residue modulo 4. Test q=27, u=v=1 and d=1, and then increase d by one to examine the cutoff. Divisibility of valley differences alone leaves replay at a specified start unsettled. The criterion screens repetitive windows without requiring closure.

</details>

**如何着手**　单段的两条望远镜等式给出首尾仿射关系。以该段输出与输入之差为变量，沿重复段追踪二的幂。反向要从同余构造每个正奇点并检查末谷的模 4 余数。先试 q=27、u=v=1、d=1，再将 d 加一检验阈值。若只求谷差的整除式，仍不能判定某个给定起点能否重放。这个检验可删去结构重复的窗口候选，不要求完整闭合。

**纸面推导**

写 P=3^R，Q=2^L。设某段首谷为 y，峰为 p，末谷为 z。逐步对上升点加 1、下降点减 1 得 2^u(p+1)=3^u(y+1)，4^v(z−1)=3^v(p−1)，因而 Qz=Py+D。反过来若 y,z 为 3 模 4 的正整数且满足此仿射关系，则
3^R(y+1)=2^u[4^v(z−1)+2·3^v]。
故 A=(y+1)/2^u 是正偶数。令 p=3^u A−1 即得两条等式。又 B=(p−1)/4^v=(z−1)/3^v 为正偶整数，因 4^v 与 3^v 互素。段内点分别取 3^i 2^(u−i)A−1 和 3^j4^(v−j)B+1，0≤i≤u，0≤j≤v，两列在峰相接，逐点为正奇数，满足对应的边。
在有理数上从 q₀=q 按 qᵢ₊₁=(Pqᵢ+D)/Q 生成正数。令 Z=Pq+D−Qq，差分给 qᵢ₊₁−qᵢ=P^i Z/Q^(i+1)。若真实重放，末差被 4 整除，P 为奇数，故 4Q^d 整除有号整数 Z。若该整除成立，则所有差是 4 的整数倍，所有 qᵢ 都是 3 模 4 的正整数，逐段用上述构造。4Q^d=2^(dL+2) 即题定模数。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let seg := fun (n : ℕ) (x a : ℕ → ℕ) =>
      (∀ i ≤ n, x i % 2 = 1) ∧
      (∀ i < n, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    ∀ d u v q : ℕ, 0 < d → 0 < u → 0 < v → q % 4 = 3 →
      let R := u + v;
      let L := u + 2 * v;
      let D := 3 ^ v * (3 ^ u - 2 ^ u) + 2 ^ u * (4 ^ v - 3 ^ v);
      let w : ℕ → ℕ := fun i => if i % R < u then 1 else 2;
      let N := 2 ^ (d * L + 2);
      ((∃ x : ℕ → ℕ, seg (d * R) x w ∧ x 0 = q ∧
        ∀ j ≤ d, x (j * R) % 4 = 3) ↔
       ((3 ^ R * q + D) % N = (2 ^ L * q) % N)))
~~~

</details>

## arc-gap-products

**两条奇弧失配前后的共同乘积因子**　数学推导　[L-collatz-arc-gap-products](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-arc-gap-products)

取 n≥0，两条 n 步正奇路径相同时刻从不相等，每步满足 2^a x后=3x前+1。两条赋值字分别为 a,b，均为正整数。令 zᵢ 为时刻 i 的两点绝对差，D 为 i&lt;n 中 aᵢ≠bᵢ 的位置集，U 是所有位置 min(aᵢ,bᵢ) 之和，V 只在 D 上求和。给定正整数 L,R 满足 Lzₙ=Rz₀，证明有正整数 c 与 R 同奇偶，且 R∏\_{i∈D}zᵢ=2^V·3^(n−|D|)·c，L∏\_{i∈D}zᵢ₊₁=2^U·c。空积取 1。

<details><summary>English statement and starting points</summary>

Take two n-step positive odd paths for n≥0 with unequal points at every common time. Edges obey 2^a x\_next=3x\_current+1. Write a,b for the positive exponent words, zᵢ for the absolute gap and D for the positions i&lt;n with aᵢ≠bᵢ. Sum min(aᵢ,bᵢ) over all positions to get U and over D to get V. Given positive integers L,R with Lzₙ=Rz₀, prove that a positive integer c of the same parity as R satisfies both R∏\_{i∈D}zᵢ=2^V·3^(n−|D|)·c and L∏\_{i∈D}zᵢ₊₁=2^U·c. Empty products are one.

Multiply the gap relations at matching positions only, retaining both products from omitted positions. At each mismatch use oddness of the outputs to read the exact power of two in the input gap. Two separate lower bounds would lose the common factor and its parity. Test the empty mismatch set and equal endpoint gaps first. The result applies to a cycle and its nonzero translate. A pair coalescing midway has a zero gap and would not refute the claim.

</details>

**如何着手**　先在赋值相同的位置乘差分等式，把未乘入的位置同时留在分子与分母。在赋值不同时，利用输出为奇数读出当前差的精确二进赋值。要保留同一个余因子和它的奇偶，分别给两个下界还不够。可先核对 D 为空及两个端点差相同的例子。交付后可用于真圈及其非零平移。若两路中途合流，零差不能用于反驳本题。

**纸面推导**

写 P=∏_{i∈D} zᵢ，Q=∏_{i∈D} zᵢ₊₁，d=|D|。在匹配位置有 2^aᵢ zᵢ₊₁=3zᵢ。相乘后补回 D 的两份积，用全体相邻差比乘积 zₙ/z₀=R/L，得到 2^(U−V) RP=3^(n−d)LQ。
失配时 3zᵢ=|2^aᵢ xᵢ₊₁−2^bᵢ yᵢ₊₁|。提出两幂中较小者，余差为奇数，故 P=2^V w，w 是正奇数。代入得 2^U Rw=3^(n−d)LQ。互素性给 3^(n−d) 整除 Rw，取 c=Rw/3^(n−d)。它与 R 同奇偶，回代即得两式。整个推导允许 D 为空或 n=0。
例如两条一步弧 3→5、1→1 给 z₀=2,z₁=4，取 L=1,R=2，U=V=1，得到 c=2。若两路来自同一真圈与非零平移，L=R=1，最高奇点为 M，则 2^U≤(M−1)^d。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let seg := fun (n : ℕ) (x a : ℕ → ℕ) =>
      (∀ i ≤ n, x i % 2 = 1) ∧
      (∀ i < n, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    ∀ (n : ℕ) (x y a b : ℕ → ℕ), seg n x a → seg n y b →
      (∀ i ≤ n, x i ≠ y i) →
      let z := fun i => Nat.dist (x i) (y i);
      let D := (Finset.range n).filter fun i => a i ≠ b i;
      let U := ∑ i ∈ Finset.range n, min (a i) (b i);
      let V := ∑ i ∈ D, min (a i) (b i);
      ∀ L R : ℕ, 0 < L → 0 < R → L * z n = R * z 0 →
        ∃ c : ℕ, 0 < c ∧ c % 2 = R % 2 ∧
          R * (∏ i ∈ D, z i) = 2 ^ V * 3 ^ (n - D.card) * c ∧
          L * (∏ i ∈ D, z (i + 1)) = 2 ^ U * c)
~~~

</details>

## arc-shift-clock

**至多两处循环失配迫使整周时钟指数接近**　数学推导　[L-collatz-arc-shift-clock](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-arc-shift-clock)

取 K&gt;1 个互异正奇点组成一圈，所有下标按 K 循环。每步满足 2^aᵢ xᵢ₊₁=3xᵢ+1，赋值 aᵢ 是正整数，A 是全部赋值之和。若对某个 0&lt;h&lt;K，至多两个下标 i 满足 aᵢ≠aᵢ₊ₕ，证明同时有 3^K&lt;2^A 及 4^(K+1)(2^A−3^K)²&lt;K²·3^K·4^A。所有回边均参与比较，h 无需与 K 互素。

<details><summary>English statement and starting points</summary>

Take a cycle of K&gt;1 distinct positive odd points with indices modulo K. Each edge satisfies 2^aᵢ xᵢ₊₁=3xᵢ+1 for positive integral aᵢ, with total A. If for some 0&lt;h&lt;K at most two positions i satisfy aᵢ≠aᵢ₊ₕ, prove both 3^K&lt;2^A and 4^(K+1)(2^A−3^K)²&lt;K²·3^K·4^A. Include the wraparound edge in the comparison. The shift h need not be coprime to K.

Compare two phases by separating matches and mismatches and bound the product of the two input gaps at mismatches. Then use the ratio between the highest and lowest odd points and the lap product to remove all height parameters. Handle zero and one mismatch and preserve strictness. A formal cyclic word without a positive integer realization would not refute this claim. The test excludes near repetitions using K and A alone, but it does not exclude them at all clocks.

</details>

**如何着手**　先把两条不同相位的轨道按匹配位置和失配位置分组，控制失配处两个奇点差的乘积。再将最高奇点与最低点之比接到整周乘积，消掉高度。要排除零处和一处失配，保留严格不等号。给出某个形式周期字不够反驳，须有整圈正整数实现。该判据可只用 K,A 排除近重复，但尚未对所有时钟排除这种圈。

**纸面推导**

记最高奇点 M、最低点 m，zᵢ=|xᵢ−xᵢ₊ₕ|>0。无失配时沿一周乘 2^aᵢ zᵢ₊₁=3zᵢ 得 2^A=3^K，不可能。恰一处则原字和平移字总赋值不同，也不可能。记两个失配位置为 D。对匹配处相乘，令 P=∏_{i∈D}zᵢ，Q=∏_{i∈D}zᵢ₊₁，得 2^(∑匹配 aᵢ) P=3^(K−2) Q。因此 3^(K−2) 整除 P，且两个失配处的差都是偶数，故 4·3^(K−2)≤P≤(M−1)²。
任意奇步满足 xᵢ₊₁+1≤(3/2)(xᵢ+1)。从最低点走到最高点至多 K−1 步，故 M+1≤(3/2)^(K−1)(m+1)。结合上一严格比较 M−1<M+1 得 4^K<3^K(m+1)²。又
3^K/2^A=∏_{i<K}(1−1/(3xᵢ+1))<1，
其距 1 的差至多 ∑_{i<K}1/(3xᵢ+1)≤K/(3m+1)≤K/(2(m+1))。平方后代入刚得的严格界即成。若一个给定时钟满足反向非严格比较，则该时钟上所有真平移至少有三处失配。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let cyc := fun (K : ℕ) (x a : ℕ → ℕ) =>
      1 < K ∧ Set.InjOn x (Set.Iio K) ∧
      (∀ i < K, x i % 2 = 1 ∧ 0 < a i ∧
        2 ^ a i * x ((i + 1) % K) = 3 * x i + 1);
    ∀ (K h : ℕ) (x a : ℕ → ℕ), cyc K x a → 0 < h → h < K →
      ((Finset.range K).filter fun i => a i ≠ a ((i + h) % K)).card ≤ 2 →
      let A := ∑ i ∈ Finset.range K, a i;
      3 ^ K < 2 ^ A ∧ 4 ^ (K + 1) * (2 ^ A - 3 ^ K) ^ 2 < K ^ 2 * 3 ^ K * 4 ^ A)
~~~

</details>
