# 旋转分子的公因数与正整数周期

[全辑索引](../README.md) · [约分分母、余数计数与真实整数回返](integer_plus.md)

本页列出数学题面和研究提示。折叠的 Lean 部分是需要证明的命题类型。条件定理只证明显式前提下的结论。

- [旋转分子去重与首个正返回](#integer-rotation)　等价定理
- [两次旋转的最大公因数与弧长](#integer-displacement)　数学推导
- [非整数闭合的平均公因数至多一半](#integer-half)　等价定理
- [从有序对公因数总和到正周期点有界](#integer-criterion)　等价定理

把循环二进字旋转到每个切口，列出仿射分子的不同取值。分母能否约尽，取决于整张表的算术结构。最大公因数的平均把整数圈与正有理圈分开。

在正整数上，快捷映射 $T$ 对偶数减半，对奇数取 $(3x+1)/2$。$F_3$ 指所有能经正步数回到自身的正整数有共同上界。它允许有限多只非平凡圈，也不涉及逃逸。

### 约定

长 $n\ge1$ 的字 $s$ 按模 $n$ 延拓，$s_i\in\{0,1\}$。要求奇重 $K=\sum_{0\le i<n}s_i\ge1$，$D=2^n-3^K>0$。第 $i$ 个切口的相对奇位置集、仿射分子与去重集为
$$U_i=\{0\le t<n:s_{i+t}=1\},\qquad
F_i=\sum_{t\in U_i}2^t3^{\#\{j\in U_i:j>t\}},\qquad
R=\{F_i:0\le i<n\}.$$
写 $p=|R|$、$g=\gcd(D,F_0)$、$Q=D/g$，并记
$$E=\sum_{(u,v)\in R^2}\gcd(D,|u-v|).$$
这里使用有序对，含全部对角，每个对角项为 $D$。旋转引理给出 $p$ 和 $Q$ 的动力学含义。下文说本原字，指 $p=n$。$k$ 表示首 $p$ 位中的奇重。相继日期的间隔沿正方向取，回到组内唯一元素时走满 $p$ 步。

### 校验例

- 字 10 的 $D=1$、$R=\{1,2\}$、$p=2$、$E=4$。连写任意多次仍有 $p=2$ 与 $E/D=4$，所以若开放上界成立，常数至少为 4。
- 字 11100 的 $D=5$，旋转分子依次为 $19,31,49,76,38$。模 5 的组大小为 $2,2,1$，故 $E=9\cdot5+16=61$。其正有理圈的最简分母为 5。这个例子给非整分母的最佳统一常数提供下界 $61/125$，下文给出 $1/2$ 的上界。
- 对每个充分大的 $n$，只写一个 1，便有 $p=n$ 和 $D=Q=2^n-3$。当 $n\ge19$ 时，$Q\ge8^2\cdot3^8$。将 [integer-sliding-gcd](integer_plus.md#integer-sliding-gcd) 对 $c\in R$ 求和并取 $h=8$ 得 $2E/D-p^2\le-n^2/2$。因此反例须证明超额向上无界。绝对值无界不够。

关于固定点分子及有理圈，可参见 [Halbeisen 与 Hungerbühler，1997，第 2 节](https://www.math.ch/norbert.hungerbuehler/publications/Optimal_bounds_for_the_length_of_rational_Collatz_cycles.pdf#page=2)。这里还要对不同旋转去重并识别最短回返。

## integer-rotation

**旋转分子去重与首个正返回**　等价定理　[L-collatz-integer-rotation](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-integer-rotation)

取任意长 n≥1 的循环二进字，位置从 0 起，含 K≥1 个 1，要求 D=2ⁿ−3ᴷ&gt;0。对从 i 起的 n 位，令 Fᵢ 为每个 1 所在相对位置 t 的 2ᵗ·3ʲ 之和，j 数这 n 位中严格晚于 t 的 1。令 R 为 F₀ 至 Fₙ₋₁ 的去重集，p 为其大小。快捷映射 T 在偶数处减半，奇数 x 变为 (3x+1)/2。证明 p&gt;0、p 整除 n，任意 h≥0 有 Fₕ=F₀ 当且仅当 p 整除 h。并证 D 整除 F₀ 当且仅当存在最小正返回为 p 的正整数 x，使每个 i≥0 都有 D·Tⁱ(x)=Fᵢ。

<details><summary>English statement and starting points</summary>

Take a cyclic binary word of length n≥1 with K≥1 ones and D=2ⁿ−3ᴷ&gt;0. In the n digits starting at i, let Fᵢ be the sum of 2ᵗ·3ʲ over positions t occupied by ones, with positions numbered from zero and j the number of later ones in those n digits. Let R be the set of distinct values among F₀ through Fₙ₋₁ and let p be its size. The shortcut map T halves an even input and sends an odd x to (3x+1)/2. Show that p&gt;0, p divides n, and Fₕ=F₀ holds exactly for multiples h≥0 of p. Prove also that D divides F₀ if and only if there is a positive integer x with least positive return time p such that D·Tⁱ(x)=Fᵢ for all i≥0.

An affine expansion for a prescribed endpoint and replay of valley segments are established inputs. For this paper argument, compare adjacent rotations to relate 2Fᵢ₊₁ to Fᵢ, then recover the digit from parity. Divide a return by the first positive one and examine the remainder. A proof must recover positivity, actual branches and repeated laps before the count can feed a period bound. Repeating 10 breaks a count by labelled positions. Denominator invariance alone leaves the first return unresolved.

</details>

**如何着手**　固定末点的仿射展开和谷段回放已有证明。此题的纸证先比较相邻两次旋转，写出 2Fᵢ₊₁ 与 Fᵢ 的关系，再从分子的奇偶恢复字位。把任意返回除以首个正返回并处理余数，才可用不同分子数代替周期。完整证明要同时处理正性、实际分支与多次绕行。字 10 连写显示按位置计数会失真。即使只证分母在旋转下不变，首个返回与后续的周期界仍须补齐。

**纸面推导**

记字位为 $s_i$，按模 $n$ 延拓。每一步先乘 $3^{s_i}$，再加 $s_i$，最后除以 2。从 $i$ 起的 $n$ 步复合为 $(3^Kx+F_i)/2^n$，可按步数归纳。由于 $D>0$，每份复合的正有理不动点唯一，等于 $F_i/D$。走一步后它是下一份复合的不动点，由此
$$2F_{i+1}=3^{s_i}F_i+s_iD.$$
$D$ 与 6 互素，因此各 $\gcd(D,F_i)$ 相同。上式模 2 给 $F_i\equiv s_i\pmod2$。若 $F_i=F_j$，则当前字位相同，继而下一分子相同，归纳得两份旋转字逐位相同。逆向由定义成立。

取首个正数 $b$ 使 $F_b=F_0$，因 $n$ 是一个返回而存在。前述递推使 $b$ 是全序列周期，任一返回用带余除法除以 $b$，余数也是返回或为零，故余数只能为零。前 $b$ 个分子两两不同，否则从一对重复位置向前推进到较晚一项的下标为 $b$ 时，会产生严格更短的正返回。因此 $p=b$ 且 $p\mid n$。

若 $D\mid F_0$，则 $D\mid F_i$ 对所有 $i$ 成立，$x_i=F_i/D$ 是正整数。因 $D$ 为奇数，$x_i$ 的奇偶就是 $s_i$，递推即 $T(x_i)=x_{i+1}$，最短返回是 $p$。反向在 $i=0$ 直接得到整除。这里 $x_0$ 不必是奇数或谷底。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let U : ℕ → Finset ℕ → ℕ → Finset ℕ := fun n s i => (Finset.range n).filter (fun j => (i + j) % n ∈ s); let F : ℕ → Finset ℕ → ℕ → ℕ := fun n s i => (U n s i).sum (fun t => 2 ^ t * 3 ^ ((U n s i).filter (fun j => t < j)).card); let D : ℕ → Finset ℕ → ℕ := fun n s => 2 ^ n - 3 ^ s.card; let R : ℕ → Finset ℕ → Finset ℕ := fun n s => (Finset.range n).image (F n s); ∀ (n : ℕ) (s : Finset ℕ), 0 < n → s ⊆ Finset.range n → 0 < s.card → 3 ^ s.card < 2 ^ n → let d := D n s; let p := (R n s).card; 0 < p ∧ p ∣ n ∧ (∀ h : ℕ, (F n s h = F n s 0 ↔ p ∣ h)) ∧ ((d ∣ F n s 0) ↔ (∃ x : ℕ, 0 < x ∧ T^[p] x = x ∧ (∀ j : ℕ, 0 < j → j < p → T^[j] x ≠ x) ∧ (∀ i : ℕ, d * T^[i] x = F n s i))))
~~~

</details>

## integer-displacement

**两次旋转的最大公因数与弧长**　数学推导　[L-collatz-integer-displacement](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-integer-displacement)

取任意长 n≥1 的循环二进字，位置从 0 起，含 K≥1 个 1，要求 D=2ⁿ−3ᴷ&gt;0。对从 i 起的 n 位，令 Fᵢ 为每个 1 所在相对位置 t 的 2ᵗ·3ʲ 之和，j 数这 n 位中严格晚于 t 的 1。令 g=gcd(D,F₀)，Q=D/g。对 0≤i&lt;n，0≤h≤n，数从 i 起 h 位中的 1 得 w，跨尾继续从 0 读。证明 gcd(D,|Fᵢ₊ₕ−Fᵢ|)=g·gcd(Q,|2ʰ−3ʷ|)。差为零时照常取最大公因数。

<details><summary>English statement and starting points</summary>

Take a cyclic binary word of length n≥1 with K≥1 ones and D=2ⁿ−3ᴷ&gt;0. In the n digits starting at i, let Fᵢ be the sum of 2ᵗ·3ʲ over positions t occupied by ones, with positions numbered from zero and j the number of later ones in those n digits. Write g=gcd(D,F₀) and Q=D/g. For 0≤i&lt;n and 0≤h≤n count the ones w among the h digits starting at i, wrapping at the end. Prove gcd(D,|Fᵢ₊ₕ−Fᵢ|)=g·gcd(Q,|2ʰ−3ʷ|), using the usual gcd convention at zero.

Start with the one-step relation between successive affine numerators. The paper argument iterates it modulo D and subtracts 2ʰFᵢ. Cancel 2ʰ and extract the common gcd g on the other side. A complete identity retains every prime power for the mean gcd and large denominator estimates. Testing only equality of residues misses partial cancellation. The full turn h=n checks the boundary and detects a missing g whenever reduction is nontrivial.

</details>

**如何着手**　仿射展开给出相邻旋转的递推。纸证先在模 D 下连读 h 步并减去 2ʰFᵢ，再约去与 D 互素的 2ʰ。另一侧需要从各分子提取相同的公因数 g。完整等式逐对保留模数的全部素数幂，可用于平均公因数与大分母的估计。只证两余数相等的情形会丢掉部分约分。取 h=n 可核对整圈边界，漏掉 g 会使分母已约分的例子失效。

**纸面推导**

仍由一周仿射展开与不动点唯一性得 $2F_{i+1}=3^{s_i}F_i+s_iD$。因 $\gcd(D,6)=1$，所有 $F_i$ 与 $D$ 的公因数同为 $g=\gcd(D,F_0)$。写 $Q=D/g$。沿任意 $h$ 步递推，逐次约去模 $D$ 为零的加项，得到
$$2^h(F_{i+h}-F_i)\equiv(3^w-2^h)F_i\pmod D.$$
$w$ 数这 $h$ 步中的奇位。左边的 $2^h$ 不影响和 $D$ 的最大公因数。右边抽出 $g$ 后，$F_i/g$ 与 $Q$ 互素。两侧分别取最大公因数就得所求。$h=0$ 两差均为零，右边为 $gQ=D$。跨越圈尾只须按模 $n$ 读原字。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let U : ℕ → Finset ℕ → ℕ → Finset ℕ := fun n s i => (Finset.range n).filter (fun j => (i + j) % n ∈ s); let F : ℕ → Finset ℕ → ℕ → ℕ := fun n s i => (U n s i).sum (fun t => 2 ^ t * 3 ^ ((U n s i).filter (fun j => t < j)).card); let D : ℕ → Finset ℕ → ℕ := fun n s => 2 ^ n - 3 ^ s.card; let R : ℕ → Finset ℕ → Finset ℕ := fun n s => (Finset.range n).image (F n s); ∀ (n : ℕ) (s : Finset ℕ), 0 < n → s ⊆ Finset.range n → 0 < s.card → 3 ^ s.card < 2 ^ n → let d := D n s; let g := Nat.gcd d (F n s 0); ∀ i h : ℕ, i < n → h ≤ n → let w := ((Finset.range h).filter (fun j => (i + j) % n ∈ s)).card; Nat.gcd d ((F n s (i + h) - F n s i) + (F n s i - F n s (i + h))) = g * Nat.gcd (d / g) ((2 ^ h - 3 ^ w) + (3 ^ w - 2 ^ h)))
~~~

</details>

## integer-half

**非整数闭合的平均公因数至多一半**　等价定理　[L-collatz-integer-half](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-integer-half)

取任意长 n≥1 的循环二进字，位置从 0 起，含 K≥1 个 1，要求 D=2ⁿ−3ᴷ&gt;0。对从 i 起的 n 位，令 Fᵢ 为每个 1 所在相对位置 t 的 2ᵗ·3ʲ 之和，j 数这 n 位中严格晚于 t 的 1。令 R 为 F₀ 至 Fₙ₋₁ 的去重集，p 为其大小。对 R 中全部有序对 u,v 累加 gcd(D,|u−v|) 得 E，含对角，每个对角项为 D。证明 2E≤Dp² 当且仅当 D 不整除 F₀。这个判据对任何起始位置成立，也允许同一短字连写多次。

<details><summary>English statement and starting points</summary>

Take a cyclic binary word of length n≥1 with K≥1 ones and D=2ⁿ−3ᴷ&gt;0. In the n digits starting at i, let Fᵢ be the sum of 2ᵗ·3ʲ over positions t occupied by ones, with positions numbered from zero and j the number of later ones in those n digits. Let R be the set of distinct values among F₀ through Fₙ₋₁ and let p be its size. Sum gcd(D,|u−v|) over all ordered pairs u,v in R to obtain E, counting each diagonal term as D. Prove that 2E≤Dp² holds exactly when D does not divide F₀. Every initial position and every number of repetitions of a shorter word are allowed.

Use the displacement identity and group Fᵢ by residue modulo D. The paper proof examines successive visits within each group. For Q=D/gcd(D,F₀)=5, returns in two steps are possible, so use the order of 2 modulo 5. The word 11100 gives E/(Dp²)=61/125, ruling out a universal bound of 0.48. A full proof for the finiteness criterion bounds the sum of squared group sizes and includes partially cancelled pairs. Large denominators alone miss short gaps.

</details>

**如何着手**　从旋转分子与弧长的等式出发，纸证按 Fᵢ 模 D 的余类分组，在每组内部只看相继出现的两个位置。分母 Q=D/gcd(D,F₀) 为 5 时两步就可同余，需使用 2 模 5 的阶。字 11100 实得 E/(Dp²)=61/125，故 0.48 的普遍上界不成立。完整证明要控制所有余类大小的平方和，再计入部分约分对，供周期有限性的等价判据使用。只解决大分母会遗漏短间距。

**纸面推导**

用旋转递推和首返的证明，$R$ 恰由前 $p$ 个不同分子组成，字以 $p$ 为周期。设这 $p$ 位的奇重为 $k$，则 $K=k(n/p)$，故 $3^k<2^p$。置 $g=\gcd(D,F_0)$ 和 $Q=D/g$。$Q=1$ 时每个分子都被 $D$ 整除，$E=Dp^2$，又 $p>0$。以下令 $Q>1$，于是 $Q\ge5$，$\gcd(Q,6)=1$。

把前 $p$ 个位置按 $F_i\bmod D$ 分组，各组大小记 $a_r$，平方和为 $S$。在每组内部按环序取相继位置作弧。单元素组取长 $p$ 的整周。一弧长 $h$、奇重 $w$，由两次旋转等式有 $Q\mid 2^h-3^w$。长度 1 时差的绝对值只能是 1，长度 2 时为 3、1 或 5，最后一种要求 $Q=5$ 且 $w=2$。

若 $Q\ne5$，每弧至少 3 位。各组单独绕一周得 $a_r\le p/3$，故 $S\le p^2/3$。若 $Q=5$，由 $3\equiv2^{-1}\pmod5$，$2^{h+w}\equiv1\pmod5$。2 模 5 的阶是 4，因而每弧 $h+w\ge4$。对一组求和得 $4a_r\le p+k$。$3^k<2^p$ 和 $3^2>2^3$ 迫使 $3k<2p$，故 $a_r\le5p/12$。非负数总和为 $p$、每项不超过 $5p/12$ 时，平方和至多
$$2(5p/12)^2+(p/6)^2=3p^2/8.$$
确实在两个未达上限的正项间由小向大搬移，直至一项取端点，平方和不减，有限步后至多一个内点。两种分母合得 $8S\le3p^2$。

同余对贡献 $D$，其余对的贡献是 $D$ 的真因子，因 $\gcd(D,6)=1$ 至多 $D/5$。故 $E\le D(S+(p^2-S)/5)\le Dp^2/2$。这里仅对 $R$ 内不同值建立位置表，求和时同一个值与自身所成的有序对仍保留。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let U : ℕ → Finset ℕ → ℕ → Finset ℕ := fun n s i => (Finset.range n).filter (fun j => (i + j) % n ∈ s); let F : ℕ → Finset ℕ → ℕ → ℕ := fun n s i => (U n s i).sum (fun t => 2 ^ t * 3 ^ ((U n s i).filter (fun j => t < j)).card); let D : ℕ → Finset ℕ → ℕ := fun n s => 2 ^ n - 3 ^ s.card; let R : ℕ → Finset ℕ → Finset ℕ := fun n s => (Finset.range n).image (F n s); let E : ℕ → Finset ℕ → ℕ := fun d r => r.sum (fun u => r.sum (fun v => Nat.gcd d ((u - v) + (v - u)))); ∀ (n : ℕ) (s : Finset ℕ), 0 < n → s ⊆ Finset.range n → 0 < s.card → 3 ^ s.card < 2 ^ n → let d := D n s; let p := (R n s).card; ((2 * E d (R n s) ≤ d * p ^ 2) ↔ (¬ d ∣ F n s 0)))
~~~

</details>

## integer-criterion

**从有序对公因数总和到正周期点有界**　等价定理　[L-collatz-integer-criterion](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-integer-criterion)

取任意长 n≥1 的循环二进字，位置从 0 起，含 K≥1 个 1，要求 D=2ⁿ−3ᴷ&gt;0。对从 i 起的 n 位，令 Fᵢ 为每个 1 所在相对位置 t 的 2ᵗ·3ʲ 之和，j 数这 n 位中严格晚于 t 的 1。令 R 为 F₀ 至 Fₙ₋₁ 的去重集，p 为其大小。对 R 中全部有序对 u,v 累加 gcd(D,|u−v|) 得 E，含对角，每个对角项为 D。快捷映射 T 在偶数处减半，奇数 x 变为 (3x+1)/2。证明以下两件事等价。全体能在正步数回到自身的正整数有共同上界。存在自然数 C，使上述所有字同时满足 2E≤D(p²+C)。只证等价性。

<details><summary>English statement and starting points</summary>

Take a cyclic binary word of length n≥1 with K≥1 ones and D=2ⁿ−3ᴷ&gt;0. In the n digits starting at i, let Fᵢ be the sum of 2ᵗ·3ʲ over positions t occupied by ones, with positions numbered from zero and j the number of later ones in those n digits. Let R be the set of distinct values among F₀ through Fₙ₋₁ and let p be its size. Sum gcd(D,|u−v|) over all ordered pairs u,v in R to obtain E, counting each diagonal term as D. The shortcut map T halves an even input and sends an odd x to (3x+1)/2. Prove the equivalence of two assertions. The positive integers returning to themselves after a positive number of steps are uniformly bounded. There exists a single natural number C such that 2E≤D(p²+C) for every word above. Only the equivalence is required.

The established integer return identity gives D&gt;0 and Dx=F₀. Begin with a least return and prove that p equals its length. Use the sum to bound lengths and then show that each short word allows at most one initial value. Conversely the paper argument needs the half bound for nonintegral cycles and deduplication of repeated laps. Repeating 10 breaks a count with multiplicity. Both implications connect a separate gcd estimate to boundedness of periodic points. The equivalence alone does not decide that estimate.

</details>

**如何着手**　已证的整数返回公式给出 D&gt;0 及 Dx=F₀。纸证从任一真实周期点的最短返回入手，先证 p 就是周期，代入总和取得长度上界，再说明每个短字只给一个起点。反向要处理全部二进字，需要非整有理圈的半界与多次绕行去重。字 10 连写会破坏按出现次数计的版本。完整双向证明可把独立的公因数估计接到正周期点有界，单独的等价性不判定该估计。

**纸面推导**

若全体正周期点都不超过 $B$，取 $C=B^2$。对于不整除的字，平均公因数的半界已给所求。对于整除的字，旋转分子除以 $D$ 得正整数圈的 $p$ 个互异点，因此 $p\le B$。又 $E=Dp^2$，故 $2E\le D(p^2+C)$。

反向设这样的 $C$ 存在。任取正周期点 $x$，以最小正回返 $n$ 列出快捷奇偶字。正整数不可能全程减半后返回，故 $K\ge1$。由仿射展开 $2^n x=3^K x+F_0$，其中 $F_0>0$，故 $2^n>3^K$ 且 $D x=F_0$。同样 $F_i=D T^i(x)$。最小性保证 $0$ 到 $n-1$ 的整数状态互异，否则重复的两点同时向前走到较晚者回到 $x$，产生更早正返回。于是 $p=n$，$E=Dn^2$，得到 $n^2\le C$。只有有限多个长度不超过 $C$ 的二进字，且 $D>0$ 时每字至多恢复一个 $F_0/D$。所有这些正整数取最大值并添 0 作保底，即给全体正周期点的共同上界。等价命题不判定任何一侧的真值。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let U : ℕ → Finset ℕ → ℕ → Finset ℕ := fun n s i => (Finset.range n).filter (fun j => (i + j) % n ∈ s); let F : ℕ → Finset ℕ → ℕ → ℕ := fun n s i => (U n s i).sum (fun t => 2 ^ t * 3 ^ ((U n s i).filter (fun j => t < j)).card); let D : ℕ → Finset ℕ → ℕ := fun n s => 2 ^ n - 3 ^ s.card; let R : ℕ → Finset ℕ → Finset ℕ := fun n s => (Finset.range n).image (F n s); let E : ℕ → Finset ℕ → ℕ := fun d r => r.sum (fun u => r.sum (fun v => Nat.gcd d ((u - v) + (v - u)))); ((∃ B : ℕ, ∀ x a : ℕ, 0 < x → 0 < a → T^[a] x = x → x ≤ B) ↔ (∃ C : ℕ, ∀ (n : ℕ) (s : Finset ℕ), 0 < n → s ⊆ Finset.range n → 0 < s.card → 3 ^ s.card < 2 ^ n → let d := D n s; let p := (R n s).card; 2 * E d (R n s) ≤ d * (p ^ 2 + C))))
~~~

</details>
