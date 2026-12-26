# 奇弧上的低点、重放和预测

[全辑索引](../README.md) · [奇弧的重放与整数分离](arc_plus.md)

本页列出数学题面和研究提示。折叠的 Lean 部分是需要证明的命题类型。条件定理只证明显式前提下的结论。

- [把首个异常步缩短两次除二后的误差](#arc-lift-budget)　数学推导
- [以前缀分配权重的奇弧终点计数](#arc-prefix-capacity)　数学推导
- [平方高度内二值窗口必有预测误差](#arc-binary-prediction)　数学推导
- [从互异开弧的末点界到全部正周期点有界](#arc-lift-finiteness)　条件定理
- [平方高度下预测四次除二与更长下降的代价](#arc-tail-choice)　数学推导

第一条路线把首点 4v+1 改成 v，考察其后出现的严格新低点。第二条路线把一条弧切成许多重叠的窗口。可按已经读到的赋值选择预测，但具有相同前缀的窗口必须得到相同预测。

## 约定

一条 d 步奇弧列出 d+1 个正奇点，边满足 2^a·x后=3x前+1。正整数 a 是精确除二次数，因为输出为奇数。若要求互异，首尾也要不同。二值指赋值只取 1、2。快捷映射 T 在偶数时减半，在奇数 x 时给 (3x+1)/2。一条赋值 a 的奇边对应 a 个快捷步。F₃ 指全部正快捷周期点有统一上界，未要求它们只属于 1、2 的平凡圈。

## arc-lift-budget

**把首个异常步缩短两次除二后的误差**　数学推导　[L-collatz-arc-lift-budget](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-arc-lift-budget)

取 d≥1，互异正奇点 x₀,…,x\_d 以 2^aᵢ xᵢ₊₁=3xᵢ+1 相连，i&lt;d，aᵢ 为正整数。末点 y=x\_d 严格最低，4y≤x₀≤5y 且 a₀≥3。令 A 为这 d 个赋值之和。证明存在整数 v≥y 满足 x₀=4v+1，且 v+1/3≤y·2^A/(4·3^d)≤v(1+d/(3y))。两侧都允许取等。

<details><summary>English statement and starting points</summary>

Take d≥1 and distinct positive odd points x₀,…,x\_d with 2^aᵢ xᵢ₊₁=3xᵢ+1 for i&lt;d and positive integral aᵢ. The last point y=x\_d is the strict minimum, 4y≤x₀≤5y and a₀≥3. Write A for the sum of all d exponents. Prove that there exists an integer v≥y with x₀=4v+1 and v+1/3≤y·2^A/(4·3^d)≤v(1+d/(3y)). Equality is allowed at either end.

The odd path product follows by multiplying the edge equations. Use the first edge modulo 8 to find a smaller predecessor of the same successor. Keep its correction separately and sort the remaining inputs by size. Both bounds and the integral predecessor are needed to restrict the open path problem to v−y&lt;d. The shortened path need not be injective. Test the equality on the single edge from 5 to 1. A disproof must respect distinctness on the original path and all end and first edge conditions.

</details>

**如何着手**　奇弧乘积公式可从单边等式相乘得到。先用首步的模 8 条件寻找同一后继的较小前驱，保留其首项修正，再将其余输入按大小排序。交付两侧界和前驱的整数表示，可将开弧排除问题限制到 v−y&lt;d。缩短后不再保证全弧互异，不能对整列直接套用互异奇弧界。可先检查 5 到 1 的一步等号。若要反驳，须有原弧互异且满足全部末点和首步条件的实例。

**纸面推导**

由 8 整除 3x₀+1 知 x₀≡5 模 8，故 v=(x₀−1)/4 为正奇数且 v≥y。因 3x₀+1=4(3v+1)，把 x₀ 换成 v，首步赋值换成 a₀−2，其余边不变。将新弧的 d 个单步等式相乘并消去中间值，得
E=y·2^A/(4·3^d)=v(1+1/(3v))∏_{1≤i<d}(1+1/(3xᵢ))。
其余因子至少为 1，故 E≥v+1/3。只把内点从小到大排为 z₁,…,z_{d−1}，因均为大于 y 的互异奇数，有 zⱼ≥y+2j。初因子至多 1+1/(3y)。若已取 j 个因子后的乘积至多 1+j/(3y)，乘入 zⱼ 对应因子，增量至多 (1+j/(3y))/(3(y+2j))≤1/(3y)。由归纳得 E≤v(1+d/(3y))。若 v=xᵢ 且 1≤i<d，则奇后继的唯一性给 x₁=xᵢ₊₁，违反原弧互异。v 可以与末点重合，例如 5→1 缩成 1→1。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let path := fun (d : ℕ) (x a : ℕ → ℕ) =>
      0 < d ∧ Set.InjOn x (Set.Iic d) ∧
      (∀ i ≤ d, x i % 2 = 1) ∧
      (∀ i < d, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    let drop := fun (d : ℕ) (x a : ℕ → ℕ) =>
      path d x a ∧ (∀ i < d, x d < x i) ∧ 4 * x d ≤ x 0 ∧ x 0 ≤ 5 * x d ∧ 3 ≤ a 0;
    ∀ (d : ℕ) (x a : ℕ → ℕ), drop d x a →
      let y := x d;
      let A := ∑ i ∈ Finset.range d, a i;
      ∃ v : ℕ, y ≤ v ∧ x 0 = 4 * v + 1 ∧
        4 * 3 ^ d * (3 * v + 1) ≤ 3 * y * 2 ^ A ∧
        3 * y ^ 2 * 2 ^ A ≤ 4 * 3 ^ d * v * (3 * y + d))
~~~

</details>

## arc-prefix-capacity

**以前缀分配权重的奇弧终点计数**　数学推导　[L-collatz-arc-prefix-capacity](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-arc-prefix-capacity)

取非负整数 s,n,H。第 i 条正奇路径有 n 步，i&lt;s，每步满足 2^a x后=3x前+1，赋值 a 在 1 到 H 中。s 个终点互异且小于 2·3ⁿ。对路径 i 的第 j 步，0≤j&lt;n，给各备选赋值 t 非负实权 wᵢⱼ(t)，总和至多 1。前 j 个赋值相同的路径在该步的权表必须相同，包括 j=0。证明各路径上实际赋值所得权的乘积，跨路径求和至多 1。允许路径相交。

<details><summary>English statement and starting points</summary>

Let s,n,H be nonnegative integers. Each of s paths on positive odd integers has n steps satisfying 2^a x\_next=3x\_current+1 with a in 1 through H. The endpoints are distinct and below 2·3ⁿ. At step j, starting at zero, path i assigns nonnegative real weights wᵢⱼ(t) of total at most one to the possible exponents. Paths sharing the first j exponents must have identical tables at this step, including at j=0. Prove that the sum over paths of the products of their actual step weights is at most one. Intersections are allowed.

Use the equal word endpoint bound to rule out duplicate full exponent words, then induct from longer observed prefixes to shorter ones. Handle n=0 at the leaves and use shared tables at each branch. This permits a predictor chosen after inspecting the paths and covers both binary windows and long drops. A proof for fixed tables alone leaves the dependence on the path untreated. A counterexample with independent weights at the same prefix would violate the branch condition.

</details>

**如何着手**　可先用同字终点界排除重复的完整赋值字，再对已经出现的前缀从长到短归纳。叶子上需处理 n=0，分叉处要显式使用同前缀共享一张权表。完整结果让后来选择的预测规则也受统一限制，能用于同时研究二值窗和带长下降的窗。若只对固定权表给出证明，仍需要解决权随路径变化的一步。允许不同路径在同一前缀用不同权表会漏掉分叉约束。

**纸面推导**

两条同字路径相减并迭代得 2^A(x_n−x′_n)=3ⁿ(x₀−x′₀)，A 是该字的赋值和。两端为奇数且 3 与 2 互素，故终点差被 2·3ⁿ 整除。高度条件迫使终点相等，所以每个完整字至多出现一次。
若 s=0，和为 0。否则对任一出现过的长 j 前缀，将所有延伸它的路径从 j 到 n−1 的权乘积相加。j=n 时至多一条，空积为 1。由 j+1 回到 j，按下一个赋值 t 分组，每组的尾和至多 1。组首权只取决于这个前缀和 t，总贡献至多该前缀的权表和，故至多 1。取空前缀即得所求。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let seg := fun (n : ℕ) (x a : ℕ → ℕ) =>
      (∀ i ≤ n, x i % 2 = 1) ∧
      (∀ i < n, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    ∀ (s n H : ℕ) (x a : ℕ → ℕ → ℕ) (w : ℕ → ℕ → ℕ → ℝ),
      (∀ i < s, seg n (x i) (a i) ∧ x i n < 2 * 3 ^ n) →
      Set.InjOn (fun i => x i n) (Set.Iio s) →
      (∀ i < s, ∀ j < n, a i j ≤ H ∧
        (∀ t ∈ Finset.Icc 1 H, 0 ≤ w i j t) ∧
        (∑ t ∈ Finset.Icc 1 H, w i j t) ≤ 1) →
      (∀ i < s, ∀ l < s, ∀ j < n, (∀ r < j, a i r = a l r) →
        ∀ t ∈ Finset.Icc 1 H, w i j t = w l j t) →
      (∑ i ∈ Finset.range s, ∏ j ∈ Finset.range n, w i j (a i j)) ≤ 1)
~~~

</details>

## arc-binary-prediction

**平方高度内二值窗口必有预测误差**　数学推导　[L-collatz-arc-binary-prediction](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-arc-binary-prediction)

取整数 n≥128、K≥1，2·3^(n−1)≤K²&lt;2·3ⁿ。K+n 个互异正奇点均≤K²，以 2^a x后=3x前+1 相连，赋值为正。对 K 个连续 n 步窗，从左到右逐步预测赋值为 1 或 2。任何两窗在已读的等长赋值前缀相同时，下一预测相同，含空前缀。用 S 表示赋值都不超过 2 的窗的集合。若至少半数窗在 S 中，证明这些窗内预测错误次数严格大于 n|S|/5，重叠按窗分别计数。

<details><summary>English statement and starting points</summary>

Let n≥128 and K≥1 be integers with 2·3^(n−1)≤K²&lt;2·3ⁿ. Take K+n distinct positive odd points at most K² with edges 2^a x\_next=3x\_current+1 and positive integral a. Predict 1 or 2 successively within each of the K consecutive n-step windows. Equal exponent prefixes of equal length must receive the same next prediction, including the empty prefix. Let S consist of windows in which all exponents are at most 2. If at least half of the windows are in S, prove that the total number of prediction errors in S exceeds n|S|/5. Count overlaps separately.

Give weights 3/4 and 1/4 to correct and incorrect predictions. The prefix endpoint estimate bounds the total weight of clean windows. Use the arithmetic and geometric mean inequality for their average error rate, then check n=128 and the geometric ratio. The target includes every prefix predictor, even a majority choice made after observing the data. A single fixed predictor does not suffice. Any proposed counterexample must check all prefixes and endpoints. The result constrains nearly binary paths at square height but leaves taller paths open.

</details>

**如何着手**　先对预测正确和错误分别配 3/4、1/4 两个权。前缀终点计数给出所有干净窗的总权上界，再用算术几何平均处理平均错误率。检验 n=128 和之后的几何比即可完成严格比较。应交付对一切共享前缀预测的界，事后按多数选择也允许。仅控制固定预测器不足以得到这一结论。给出反例时须核对所有窗前缀以及末点。所得界限制平方高度内接近二值的轨道，不限制任意高峰。

**纸面推导**

记 s=|S|≥K/2>0，D 为累计错误数。对 S 的窗口应用 arc-prefix-capacity，H=2，预测值权 3/4，另一个值权 1/4。末点对应原弧的不同日期且均≤K²<2·3ⁿ。由权和上界及算术几何平均不等式，1≥s(3/4)ⁿ3^(−D/s)。若 5D≤ns，则 s≤[(4/3)3^(1/5)]ⁿ。另一方面 s²≥K²/4≥3ⁿ/6。令 B=(4/3)⁵·3，合并得到 6⁵ B^(2n)≥3^(5n)。整数比较 6⁵ B^256<3^640，且 B²<3⁵，故 n≥128 时矛盾。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let path := fun (d : ℕ) (x a : ℕ → ℕ) =>
      0 < d ∧ Set.InjOn x (Set.Iic d) ∧
      (∀ i ≤ d, x i % 2 = 1) ∧
      (∀ i < d, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    let same := fun (a : ℕ → ℕ) (i l j : ℕ) =>
      ∀ r < j, a (i + r) = a (l + r);
    ∀ (K n : ℕ) (x a : ℕ → ℕ) (p : ℕ → ℕ → Bool),
      128 ≤ n → 2 * 3 ^ (n - 1) ≤ K ^ 2 → K ^ 2 < 2 * 3 ^ n →
      path (K + n - 1) x a →
      (∀ i < K, ∀ l < K, ∀ j < n, same a i l j → p i j = p l j) →
      (∀ t < K + n, x t ≤ K ^ 2) →
      let S := (Finset.range K).filter fun i => ∀ j < n, a (i + j) ≤ 2;
      let err := fun i => ((Finset.range n).filter fun j =>
        a (i + j) ≠ (if p i j then 2 else 1)).card;
      K ≤ 2 * S.card → n * S.card < 5 * (∑ i ∈ S, err i))
~~~

</details>

## arc-lift-finiteness

**从互异开弧的末点界到全部正周期点有界**　条件定理　[L-collatz-arc-lift-finiteness](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-arc-lift-finiteness)

设存在自然数 Y，使任意 d≥1 个奇步组成的弧满足以下条件时都有 4·3^d(y+d)≤y·2^A。所列 d+1 个正奇点互异，每步 2^a x后=3x前+1，赋值 a 为正整数，A 为赋值和。末点 y≥Y 严格最低，起点在 [4y,5y]，首步赋值至少 3。证明存在自然数 B，使快捷映射下凡在某个正步数后回到自身的正整数均≤B。快捷映射对偶数减半，对奇数 x 取 (3x+1)/2。

<details><summary>English statement and starting points</summary>

Suppose a natural number Y exists such that 4·3^d(y+d)≤y·2^A on every path of d≥1 odd steps satisfying these conditions. All d+1 positive odd points are distinct. Each edge has 2^a x\_next=3x\_current+1 with positive integral a, and A sums the exponents. The last point y≥Y is the strict minimum, the start lies in [4y,5y], and the first exponent is at least 3. Prove that all positive integers returning to themselves after some positive number of shortcut steps share a natural upper bound B. A shortcut step halves an even input and sends an odd x to (3x+1)/2.

Start at the least odd member m of a primitive cycle. Replace the start by 4m+1 and check the new exponent and the next odd point. Exclude collisions of the new point with old ones, then bound the product correction by ordering odd inputs. The deliverable is an implication using the open path estimate, with unrestricted exponents and even periodic points included. A bound for minima alone needs a final finiteness argument. One failure of the path estimate would neither refute the implication nor imply infinitely many cycles.

</details>

**如何着手**　从本原圈的最小奇数 m 出发，把起点替换为 4m+1，核对首个后继和首步赋值。先证明新点不会与圈内奇点重复，再按奇点大小控制乘积修正。交付的是只假定开弧估计的蕴含式，须覆盖任意大赋值及偶周期点。若只得最低点有界，还需说明为何整圈有界。找到一条开弧违反估计不推翻这个蕴含式，也不能证明周期无限。

**纸面推导**

任取正周期点并用最短正返回得到一圈互异点。至少有一个奇点，否则各步减半。最小点 m 为奇数，否则后继更小。按顺序列出奇点 m=z₀,z₁,…,z_{d−1}，补 z_d=m。相邻奇点之间恰走 bᵢ≥1 个快捷步，满足 2^bᵢ zᵢ₊₁=3zᵢ+1，因为首步之后只做偶数减半直至遇奇。
把 z₀ 换成 4m+1 并将 b₀ 增加 2，末点保留 m。首边等式由 3(4m+1)+1=4(3m+1) 成立。新点如在原圈上，其奇后继须与 m 的奇后继相同，因为奇输出确定了精确赋值。但原圈的奇后继置换单射，这要求 4m+1=m，矛盾。新弧互异，首点在 [4m,5m]，m 为严格最低点。设新赋值和 A。由 arc-lift-budget 的排序乘积证明，v=m 给 m·2^A/(4·3^d)≤m+d/3<m+d。故必有 m<Y。每个有限个正整数 m<Y 若为周期点，只确定一条正向有限周期轨道。其有限并按确定性包含全部正周期点，取并集最大值（空时取 0）即可。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let path := fun (d : ℕ) (x a : ℕ → ℕ) =>
      0 < d ∧ Set.InjOn x (Set.Iic d) ∧
      (∀ i ≤ d, x i % 2 = 1) ∧
      (∀ i < d, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    let drop := fun (d : ℕ) (x a : ℕ → ℕ) =>
      path d x a ∧ (∀ i < d, x d < x i) ∧ 4 * x d ≤ x 0 ∧ x 0 ≤ 5 * x d ∧ 3 ≤ a 0;
    let bound := fun (Y : ℕ) =>
      ∀ (d : ℕ) (x a : ℕ → ℕ), drop d x a → Y ≤ x d →
        4 * 3 ^ d * (x d + d) ≤ x d * 2 ^ (∑ i ∈ Finset.range d, a i);
    let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2;
    (∃ Y : ℕ, bound Y) → (∃ B : ℕ, ∀ x : ℕ, 0 < x →
      (∃ k : ℕ, 0 < k ∧ T^[k] x = x) → x ≤ B))
~~~

</details>

## arc-tail-choice

**平方高度下预测四次除二与更长下降的代价**　数学推导　[L-collatz-arc-tail-choice](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-arc-tail-choice)

取整数 n≥128、K≥1，2·3^(n−1)≤K²&lt;2·3ⁿ。K+n 个互异正奇点位于 [65,K²]，各步 2^a x后=3x前+1，a 为正整数。对 K 个连续 n 步窗逐步选择一个集合，或取 {1,4}，或取 {1} 与所有至少为 5 的整数。已读等长赋值前缀相同时，下一选择必须相同，含空前缀。若实际赋值不在所选集合就算一次错误。证明所有窗口共出现严格多于 Kn/1000 次错误，重叠处按窗计。

<details><summary>English statement and starting points</summary>

Let n≥128 and K≥1 be integers with 2·3^(n−1)≤K²&lt;2·3ⁿ. Take K+n distinct positive odd points in [65,K²] with edges 2^a x\_next=3x\_current+1 and positive integral a. Within each of the K consecutive windows of n steps, choose at each step either {1,4} or the set consisting of 1 and all integers at least 5. Equal exponent prefixes of equal length require the same next choice, including the empty prefix. An error occurs when the observed exponent is outside the chosen set. Prove that the total exceeds Kn/1000, counting overlaps separately.

Use base weight 2^(1−t) on letter t and divide by 128 on an error. The two allowed sets have equal base mass. Combine prefix counting with the endpoint ratio of the whole path, remembering that one edge occurs at most n times. The desired strict count charges exponents 2 and 3 but can leave a whole tail of long drops free. A fixed choice throughout would not settle adaptive prediction. A counterexample must respect the lower bound 65, square height and all prefix constraints.

</details>

**如何着手**　给字母 t 基础权 2^(1−t)，失误则再除以 128。两种可选集合都有同样的基础权和。用前缀计数和整弧的首末点比控制各窗超额赋值之和，注意乘积中同一条边最多计 n 次。交付严格的异常次数界，其中赋值 2 和 3 必收费，长下降可整组不收费。固定选一侧的结论不能替代自适应预测。若要反驳须同时满足下界 65、平方高度和所有前缀的一致性。

**纸面推导**

取 H 为弧上最大赋值。对字母 t≥1 赋基础权 2^(1−t)，总和 2。所选集合的基础权和均为 9/8。集合外再乘 1/128 后总和为 Z=9/8+7/1024=1159/1024。限制到 t≤H 并除以 Z 即得可用权表。由 arc-prefix-capacity 及算术几何平均，若错误共 D 次，窗内累计 t−1 共 W，则 K≤Zⁿ·2^((W+7D)/K)。
写 L=K+n−1，整弧赋值和 A。因每边最多用 n 次，W≤n(A−L)。逐边相乘得 2^(A−L)=(x₀/x_L)∏_{i<L}((3+1/xᵢ)/2)≤K²(98/65)^L。由 K²<2·3ⁿ≤2^(2n+1) 和 K≥2^(n/2) 知 2n+1≤K/10000 且 n≤K/10000，前式在 n=128 成立且左端逐项比不超过 √2。故 2^(A−L)≤(98/65)^K·2^(2K/10000)。
若 1000D≤Kn，则 K≤[Z(98/65)2^(72/10000)]ⁿ<(43/25)ⁿ。严格号由整数比较 (1159·98·25)^10000·2^72<(1024·65·43)^10000。又 ((43/25)²/3)^128<2/3，底数小于 1，得 K²<2·3^(n−1)，矛盾。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let path := fun (d : ℕ) (x a : ℕ → ℕ) =>
      0 < d ∧ Set.InjOn x (Set.Iic d) ∧
      (∀ i ≤ d, x i % 2 = 1) ∧
      (∀ i < d, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    let same := fun (a : ℕ → ℕ) (i l j : ℕ) =>
      ∀ r < j, a (i + r) = a (l + r);
    ∀ (K n : ℕ) (x a : ℕ → ℕ) (p : ℕ → ℕ → Bool),
      128 ≤ n → 2 * 3 ^ (n - 1) ≤ K ^ 2 → K ^ 2 < 2 * 3 ^ n →
      path (K + n - 1) x a →
      (∀ i < K, ∀ l < K, ∀ j < n, same a i l j → p i j = p l j) →
      (∀ t < K + n, 65 ≤ x t ∧ x t ≤ K ^ 2) →
      let good := fun i j => a (i + j) = 1 ∨
        (if p i j then a (i + j) = 4 else 5 ≤ a (i + j));
      let err := fun i => ((Finset.range n).filter fun j => ¬ good i j).card;
      K * n < 1000 * (∑ i ∈ Finset.range K, err i))
~~~

</details>
