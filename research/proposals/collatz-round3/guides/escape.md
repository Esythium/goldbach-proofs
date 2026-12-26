# 同一高度带两次访问之间能隔多久

[全辑索引](../README.md) · [简单段的两个方向与异步会合](escape_plus.md) · [高位会合的时钟误差](escape_extra.md)

本页列出数学题面和研究提示。折叠的 Lean 部分是需要证明的命题类型。条件定理只证明显式前提下的结论。

- [由一端最低的短带检验控制任意两次访问的时差](#escape-floor-transfer)　条件定理
- [同带时差与单侧对数下界给出显式正周期点上界](#escape-floor-cycles)　条件定理
- [高起点简单段的全前缀整数判别](#escape-floor-code)　等价定理
- [在每个高位整块中构造大量真实近临界回访](#escape-floor-rotations)　数学推导

## 约定

在正整数上取快捷步 T，偶数 y 取 y/2，奇数 y 取 (3y+1)/2。给定起点 x 和非负整数 n，写 xᵢ=Tⁱx。W(x,j) 数 0≤i<j 的奇输入。S(x,n) 表示 x₀,…,xₙ 两两不同，称为简单段。记 m=min(x₀,xₙ)，M=max(x₀,xₙ)。这里 M 只看两个端点，中间的峰可以任意高。

简单段满足 M≤4m 且所有项都至少 m 时，称为合格段。H(C) 表示每个合格段都满足 n²⁰≤CM，其中 C 为非负整数。G(x,n) 表示满足 S(x,n)、所有项至少 x 且 xₙ≤4x，专取较低端在左的情形。A 和 K 在周期讨论中分别为最短快捷周期和一周奇输入数，C(n,k) 为二项式系数。F₃ 指所有正周期点存在统一上界。

分段引理 escape-floor-transfer 从合格段推出任意简单段的上界，允许内部峰值任意大。周期桥 escape-floor-cycles 加上一条明确的单侧对数近似下界便推出 F₃。幂次 20 同时留下两个余量。它与周期桥中 6 次幂的最低点界有正间隔，对同一条无重复轨道上不超过 2^(H+1) 的两个入口，奇日时差也至多为 64(2C)^(1/20)·2^(0.05H)。后一估计只适用于沿同一条轨道先后出现的入口。

## escape-floor-transfer

**由一端最低的短带检验控制任意两次访问的时差**　条件定理　[L-collatz-escape-floor-transfer](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-escape-floor-transfer)

在正整数上，快捷步 T 对偶数取半，对奇数 y 取 (3y+1)/2。由 x 出发走 n 步，令 m、M 分别为两端点的较小值和较大值。称第 0 至 n 项两两不同的段为简单段。给定非负整数 C、X。假设每条 M≤X、M≤4m 且全段各项均不低于 m 的简单段都有 n²⁰≤CM。证明每条 M≤X 的简单段都有 n²⁰≤64²⁰CM。中间各项不受 X 限制，n 可以为 0。

<details><summary>English statement and starting points</summary>

On positive integers let T halve even inputs and send odd y to (3y+1)/2. In a segment of n steps from x, let m and M be the smaller and larger endpoint values. A segment is simple if its terms at times 0 through n are pairwise distinct. Fix nonnegative integers C and X. Suppose n²⁰≤CM for every simple segment with M≤X, M≤4m and all terms at least m. Prove that every simple segment with M≤X satisfies n²⁰≤64²⁰CM. Interior values may exceed X and n may be zero.

Use the factor of two bound in both directions of a step. For a segment with an endpoint minimum, read from its higher end up to the first value at most half as large. Check that this cut is a new endpoint minimum and the remaining maximum endpoint has halved. Then split a general segment at its minimum. Supply one constant for both time orientations, allowing excursions above X. Counting visits alone misses the time spent above the band. A counterexample must verify the entire local premise at its C and X. This implication links return spans to pointwise growth and leaves a uniform C open.

</details>

**如何着手**　可用每一步的两侧比值均不超过 2 这一事实。先对一端达到全段最低值的简单段，从高端向低端读到首次不超过高端一半的位置。确认该位置能作为新一段的最低端，剩余部分的高端已经减半。再切开任意段的最低点。交付两个时间方向都适用的统一常数，尤其要允许中间越过 X。只计在低带内停留的次数会漏掉高峰上的时间。若构造反例，须先验证该 C、X 的全部局部前提。这条条件推论把同带时差问题接到逐点增长，未给出统一的 C。

**纸面推导**

先处理有一端达到全段最低点的情形，证 n≤32(CM)^(1/20)。对正整数 M 强归纳。若 M≤4m 就用前提。否则从较高端向较低端读，在首次读到 z≤M/2 时切开。因 y/2≤T(y)≤2y，两种方向都有 z>M/4，已读部分各旧点都大于 M/2。将已读部分按原时间方向放回，它是以 z 为最低端的合格段，长度至多 (CM)^(1/20)。余段最低端仍是原 m，另一端 z≤M/2，由归纳长度至多 32(CM/2)^(1/20)。因 32²⁰≤2·31²⁰，两项之和至多 32(CM)^(1/20)。零长段直接成立，C=0 时相同不等式仍有效。一般简单段选全段最低项切开，各段端点均不超过原 M。把两段估计相加再取 20 次幂即得。整个操作始终在原正向段上截取子段，不假定逆映射唯一。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let S : ℕ → ℕ → Prop := fun x n => ∀ i j : ℕ, i < j → j ≤ n → T^[i] x ≠ T^[j] x; let R : ℕ → ℕ → Prop := fun x n => S x n ∧ max x (T^[n] x) ≤ 4 * min x (T^[n] x) ∧ (∀ i : ℕ, i ≤ n → min x (T^[n] x) ≤ T^[i] x); ∀ C X : ℕ, (∀ x n : ℕ, 0 < x → R x n → max x (T^[n] x) ≤ X → n ^ 20 ≤ C * max x (T^[n] x)) → (∀ x n : ℕ, 0 < x → S x n → max x (T^[n] x) ≤ X → n ^ 20 ≤ 64 ^ 20 * C * max x (T^[n] x)))
~~~

</details>

## escape-floor-cycles

**同带时差与单侧对数下界给出显式正周期点上界**　条件定理　[L-collatz-escape-floor-cycles](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-escape-floor-cycles)

快捷步 T 把正偶数减半，把正奇数 y 送到 (3y+1)/2。设 C 是非负整数，D 是正整数。假定从任意正整数走 n≥0 步时，若含两端的全部项互异，两端较小值 m 是全段最小值，较大值 M≤4m，则 n²⁰≤CM。另假定对任意正整数 A、K，只要 A ln 2&gt;K ln 3 就有 DK⁵(A ln 2−K ln 3)≥1。证明任意正整数 x 若在某个正步数后回到自身，就有 x≤12^(2CD)。回返时间不必最短，ln 取自然对数。

<details><summary>English statement and starting points</summary>

Let T halve positive even inputs and send odd y to (3y+1)/2. Fix a nonnegative integer C and a positive integer D. Assume that for every segment of n≥0 steps from a positive integer with all terms including its endpoints distinct, if the smaller endpoint m is the minimum and the larger endpoint M satisfies M≤4m, then n²⁰≤CM. Also assume that for all positive integers A,K with A ln 2&gt;K ln 3, one has DK⁵(A ln 2−K ln 3)≥1. Prove x≤12^(2CD) for every positive integer x returning to itself after a positive number of steps. The return time need not be minimal. The logarithms are natural.

Pass to a shortest period and follow the cycle from its minimum to its predecessor. An odd input increases, so the cut ends at twice the minimum. Use the full cycle log correction in peak-harmonic and the fixed odd count bound in peak-bounded-k to control the minimum and then any periodic point. Carry the constants back to every returning start. Including the repeated endpoint would violate simplicity. A counterexample must satisfy both universal hypotheses. The implication supplies the uniform bound for F₃, allows nontrivial cycles and leaves escape undecided. Both premises remain explicit.

</details>

**如何着手**　先取最短周期，再从最低点走到它的圈内前驱。奇输入必上升，故所截段的末点恰为最低点的两倍。用整圈对数校正界 peak-harmonic 和固定奇步数界 peak-bounded-k，分别限制最低点与任意周期点。交付要把常数传到任意正回返起点，不能把重复终点也塞进简单段。反例须同时满足两条全称假设。结论给出 F₃ 所需的统一上界，容许非平凡圈，且不裁决逃逸。两个前提都明确保留。

**纸面推导**

对给定 x 取最短正周期 A。一周的 A 项互异，否则由确定性沿余段走到 x 得到更短返回。记一周奇输入数 K、最低点 m。全偶只会下降，故 K≥1。最低点的前驱必为 2m，因为奇步严格上升。旋转后从 m 走到 2m 的 A−1 步是合格段，且末尾删去的是偶步，故 K≤A−1，K²⁰≤2Cm。将每一步的 2T(y)/y 相乘并取对数，得 A ln2−K ln3 等于所有奇输入的 ln(1+1/(3y)) 之和，严格为正且至多 K/(3m)。由第二前提 3m≤DK⁶，故 3K¹⁴≤2CD，特别 K≤2CD。为自足起见，对任意 t 步、奇输入数 w 用归纳得 2^t T^t(x)≤3^w(x+2^t−1)，因奇步增加的截距为 2^t，偶步不加。又 2T(y)≤4y 在奇步成立，偶步 2T(y)=y，故 2^A≤4^K。由 2^A−3^K 是正整数，得 x≤3^K(2^A−1)≤12^K≤12^(2CD)。未把对数逼近下界或 H(C) 本身当作已证。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let S : ℕ → ℕ → Prop := fun x n => ∀ i j : ℕ, i < j → j ≤ n → T^[i] x ≠ T^[j] x; let R : ℕ → ℕ → Prop := fun x n => S x n ∧ max x (T^[n] x) ≤ 4 * min x (T^[n] x) ∧ (∀ i : ℕ, i ≤ n → min x (T^[n] x) ≤ T^[i] x); let H : ℕ → Prop := fun C => ∀ x n : ℕ, 0 < x → R x n → n ^ 20 ≤ C * max x (T^[n] x); ∀ C D : ℕ, 0 < D → H C → (∀ A K : ℕ, 0 < A → 0 < K → (K : ℝ) * Real.log 3 < (A : ℝ) * Real.log 2 → 1 ≤ (D : ℝ) * (K : ℝ) ^ 5 * ((A : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3)) → (∀ x a : ℕ, 0 < x → 0 < a → T^[a] x = x → x ≤ 12 ^ (2 * C * D)))
~~~

</details>

## escape-floor-code

**高起点简单段的全前缀整数判别**　等价定理　[L-collatz-escape-floor-code](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-escape-floor-code)

在正整数上，T 将偶数减半，将奇数 y 送到 (3y+1)/2。取整数 n≥1 和 x≥2n·2ⁿ，写 xᵢ=Tⁱx。对 j≥0，Wⱼ 数下标 0≤i&lt;j 中的奇输入。证明下述两件事等价。一是 x₀ 到 xₙ 两两不同且都不低于 x，并有 xₙ≤4x。二是每个 1≤j≤n 都满足 2ʲ&lt;3^Wⱼ，且 3^Wₙ&lt;4·2ⁿ。两个条件中的末项均对应恰好 n 步。

<details><summary>English statement and starting points</summary>

On positive integers T halves even inputs and sends odd y to (3y+1)/2. Take integers n≥1 and x≥2n·2ⁿ and set xᵢ=Tⁱx. Let Wⱼ count odd inputs at indices 0≤i&lt;j. Prove that the following are equivalent. The first condition is that the terms from x₀ through xₙ are pairwise distinct and all at least x, with xₙ≤4x. The second is that for every 1≤j≤n one has 2ʲ&lt;3^Wⱼ, and in addition 3^Wₙ&lt;4·2ⁿ. Both terminal conditions refer to exactly n steps.

Multiply the odd step factors 3y/(3y+1) and bound their total loss by adding the deficits from 1. The starting height makes the loss smaller than the gap needed to compare integer powers. Apply the estimate first to prefixes and then to any putative repeated subsegment. The final multiplier alone misses early drops, as the even, odd, odd word has multiplier 9/8. Prove both directions, including the terminal bound and distinctness. One admissible integer pair with different truth values would refute the claim. The test counts high starts and gives no conclusion for lower entries.

</details>

**如何着手**　把奇步的 3y/(3y+1) 逐项相乘，用各项距 1 的差之和控制总损失。起点条件使损失小于比较两组整幂所需的间隔。先处理前缀，再对任何可能重复的子段重用估计。只验全长倍率会漏掉早期下降，例如奇偶字偶、奇、奇的全长倍率为 9/8。完整证明须覆盖等价两向、末项上界和互异性。反例只需一组满足起点下界且两侧真值不同的整数。该判别用于计数高起点样本，对更低入口不作结论。

**纸面推导**

设一段长度 d≤n 的轨道从 u 到 v，有 w 个奇输入，所有输入均至少 x。逐步相乘得 3^w u/(2^d v)=∏(1−1/(3y+1))，乘积限于奇输入。每个因子在 [0,1]，故总损失至多各损失之和，得到 1−1/(6·2ⁿ)≤1−n/(3x)≤3^w u/(2^d v)≤1。若全段不低于 x，对任意非空前缀取 u=x，v≥x，故 3^w≥2^d−1/6，整性与奇偶性给出 3^w>2^d。若还有 xₙ≤4x，则 3^Wₙ≤4·2ⁿ，两边奇偶不同，必严格。反过来，原始步的乘积总给 xⱼ≥3^Wⱼ x/2ʲ，故所有非空前缀终点大于 x，前述损失估计可用。若 xₙ>4x，则 3^Wₙ>4·2ⁿ−2/3，与严格上界冲突。若某个 d>0 的子段重复，取 u=v 便得 3^w≥2^d−1/6 及 3^w≤2^d，整性与奇偶性再次矛盾。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let S : ℕ → ℕ → Prop := fun x n => ∀ i j : ℕ, i < j → j ≤ n → T^[i] x ≠ T^[j] x; let W : ℕ → ℕ → ℕ := fun x n => ((Finset.range n).filter (fun i => T^[i] x % 2 = 1)).card; let G : ℕ → ℕ → Prop := fun x n => S x n ∧ (∀ i : ℕ, i ≤ n → x ≤ T^[i] x) ∧ T^[n] x ≤ 4 * x; ∀ n x : ℕ, 0 < n → 2 * n * 2 ^ n ≤ x → (G x n ↔ ((∀ j : ℕ, 0 < j → j ≤ n → 2 ^ j < 3 ^ W x j) ∧ 3 ^ W x n < 4 * 2 ^ n)))
~~~

</details>

## escape-floor-rotations

**在每个高位整块中构造大量真实近临界回访**　数学推导　[L-collatz-escape-floor-rotations](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-escape-floor-rotations)

正整数上的快捷步 T 在偶数处取半，在奇数 y 处取 (3y+1)/2。给定非负整数 n、k、b，要求 n≥1、2ⁿ&lt;3ᵏ&lt;4·2ⁿ 且 b≥2n·2ⁿ。计数所有 b≤x&lt;b+2ⁿ 的整数起点，使前 n 个输入恰有 k 个奇数，第 0 至 n 项两两不同且都不小于 x，第 n 项不超过 4x。证明这一计数乘 n 至少是二项式系数 C(n,k)。区间不要求与 2ⁿ 对齐。

<details><summary>English statement and starting points</summary>

On positive integers T halves even inputs and sends odd y to (3y+1)/2. Let n,k,b be nonnegative integers with n≥1, 2ⁿ&lt;3ᵏ&lt;4·2ⁿ and b≥2n·2ⁿ. Count integer starts b≤x&lt;b+2ⁿ for which exactly k of the first n inputs are odd, the terms at times 0 through n are pairwise distinct and all at least x, and the term at time n is at most 4x. Prove that n times this count is at least the binomial coefficient C(n,k). No alignment of the interval is required.

Use injectivity on a full block from escape-parity-code and equal cardinalities to get surjectivity. Mark the prefix multipliers of each length n word of weight k and start reading cyclically at a minimum. Use the high start test to turn good rotations into integer trajectories. A repeated word may have a shorter rotation orbit, so avoid assuming exactly n preimages. Keep arbitrary shifts, the specified weight and actual distinctness. A full admissible block with the strict reverse count would refute the bound. This quantifies a limitation of finite word filters and gives no infinite returns of one start.

</details>

**如何着手**　用 escape-parity-code 的整块单射，再由两边同为 2ⁿ 个元素得到满射。给长度 n、重 k 的字标上前缀倍率，旋转到最小倍率处起读，用高起点判别把良好旋转变成真整数轨道。重字的循环轨道可能变短，勿假设每个良字有恰好 n 个原像。证明须保留任意平移、指定位重和实际互异。一个足量整块的严格反向计数可推翻下界。该结果量化只靠有限字筛选的局限，不给出同一起点的无限回访。

**纸面推导**

给字的前 j 位赋前缀倍率 rⱼ=3^Wⱼ/2ʲ，r₀=1。rₙ>1，在 0≤j<n 处选倍率最小的下标 t。任意两个不同下标的倍率都不同，否则有正次 2 幂等于 3 幂。将字从第 t 个零基位置旋转起读，不绕末端的前缀倍率 rⱼ/rₜ 都大于 1，绕末端的为 rₙrⱼ/rₜ，同样大于 1。每个结果来自至多 n 个原字，故有至少 C(n,k)/n 个不同良字。每个良字在所给整块内恰有一个整数代表。事实上若两起点前 n 个输入奇偶相同，末值之差乘 2ⁿ 等于起点之差乘 3ᵏ，故起点同余模 2ⁿ。对所有字合起来这是整块到全部二进字的单射，两侧大小均为 2ⁿ，故满射。由高起点判别，良字的代表全满足 G，奇重仍为 k。k>n 时左侧为零，无需构造。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let S : ℕ → ℕ → Prop := fun x n => ∀ i j : ℕ, i < j → j ≤ n → T^[i] x ≠ T^[j] x; let W : ℕ → ℕ → ℕ := fun x n => ((Finset.range n).filter (fun i => T^[i] x % 2 = 1)).card; let G : ℕ → ℕ → Prop := fun x n => S x n ∧ (∀ i : ℕ, i ≤ n → x ≤ T^[i] x) ∧ T^[n] x ≤ 4 * x; ∀ n k b : ℕ, 0 < n → 2 ^ n < 3 ^ k → 3 ^ k < 4 * 2 ^ n → 2 * n * 2 ^ n ≤ b → Nat.choose n k ≤ n * ((Finset.Ico b (b + 2 ^ n)).filter (fun x => G x n ∧ W x n = k)).card)
~~~

</details>
