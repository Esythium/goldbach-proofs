# Collatz · 从开弧到周期有限性

[普通题推导](proofs.md) · [公开输入和有限检验](references.md)

普通题要求形式化一个具体的数学结论，等价题只要求证明双向推导。挑战题要求直接判断所给估计的真值。六个挑战经本文的纸面归约均与 F₃ 等价，研究方法各有侧重。F₃ 允许有限多个非平凡圈，也不排除逃逸。

| 编号 | 题目 | 目标 |
| --- | --- | --- |
| A01 | [最低端窗口中最小的时间常数](#floor-box-price) | 普通定理 |
| A02 | [从各个有限窗口延伸到全域](#floor-global-extension) | 等价归约 |
| A03 | [分叉点数决定会合误差的整数最优值](#fork-box-price) | 普通定理 |
| A04 | [二值赋值何时恰好节省一个单位的误差](#fork-binary-gap) | 等价归约 |
| A05 | [一条互异轨道在所有高度上的截断倒数和](#band-clipped-weight) | 普通定理 |
| A06 | [选取任意高处日期后的统一取整误差](#band-log-rounding) | 普通定理 |
| A07 | [双侧整数筛选后的回访判据](#cross-window-test) | 等价归约 |
| A08 | [峰高总预算恰好判别周期有限性](#peak-packing-test) | 等价归约 |
| A09 | [一次整数求和留下的两档间隔](#arc-lift-log-gap) | 普通定理 |
| A10 | [只按末点定精度的奇弧判据](#arc-lift-histogram) | 等价归约 |
| A11 | [总权中每个非零错位的二阶贡献](#bridge-side-mass) | 普通定理 |
| A12 | [同一张表中分离周期有限与旧总权消失](#bridge-two-rates) | 等价归约 |
| B01 | [一张整数表能否同时控制所有最低端弧](#floor-global-drift) | 开放挑战 |
| B02 | [所有会合对能否共享一张校正表](#fork-common-labels) | 开放挑战 |
| B03 | [入选长段及续段的低带回访界](#cross-sparse-followup) | 开放挑战 |
| B04 | [有限观察期内的峰高总预算](#peak-guard-packing) | 开放挑战 |
| B05 | [不看高处次序的提升弧下界](#arc-lift-low-sum) | 开放挑战 |
| B06 | [末点决定精度时的首达相位总权](#bridge-low-mass) | 开放挑战 |

## floor-box-price

**A01　最低端窗口中最小的时间常数**　·　普通题，纸面推导待形式化　·　[原题导读](https://github.com/Esythium/goldbach-proofs/blob/67c479d65c0dc4366e07cb84175a23fd45e50431/research/proposals/collatz-round3-challenges/guides/escape.md#escape-floor-span)

在正整数上，T 将偶数减半，把奇数 u 送到 (3u+1)/2。从 x 走 n≥0 步到 y，若含两端的各项互异，较小端 m 为全段最低点且较大端不超过 4m，就称此段合格。给定非负整数 H,B。证明能给 1 到 H 的每个整数赋整数值 v，满足 |v|≤2H 且每条全在此范围内的合格段都有 2n+v(y)≤v(x)+B，当且仅当完全落在该范围内的每个周期的最小正周期长度都不超过 B。没有周期时也包括 B=0。

**着手点与验收**

已有纸面推导，需形式化有限窗口的双向结论。从一只圈的最低点 m 切到返回前的 2m，再把两段不等式相加即可消去标号。反向把最低点的标号放在 −p，圈上其余第 i 个点放在 −2i，p 是圈长。对其他点试用最长互异前缀的两倍步数，核对能否接上终点的最长前缀。要覆盖提前出界以及终点已经入圈的段。仅算出几个窗口的最小值不能给出统一构造。这一公式把全域时间估计拆为可检查的小问题。空窗口与只有一个点时该下界都取零。

**Exact time bound in a finite window**

On positive integers T halves even u and sends odd u to (3u+1)/2. A segment from x to y in n≥0 steps qualifies if all n+1 terms are distinct, the smaller endpoint m is the minimum and the larger endpoint is at most 4m. Fix integers H,B≥0. Prove that an integer label v on each point of [1,H] with |v|≤2H can satisfy 2n+v(y)≤v(x)+B for every qualifying segment wholly in the window if and only if each cycle contained there has least period at most B. Include empty windows and B=0.

A paper derivation is available. Formalize both directions. Cut a cycle at its minimum m and at 2m to cancel labels. For the converse label m by −p and position i>0 by −2i for a cycle of length p. Off the cycle try twice the longest simple prefix length. Check paths ending on the cycle and paths about to leave the window. Testing specific windows leaves the universal construction open. This gives the finite obstruction to a global time estimate. Empty and singleton windows both cost zero.

<details><summary>Lean 4.36 · L-collatz-floor-box-price</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun u => if u % 2 = 0 then u / 2 else (3 * u + 1) / 2;
    let X : ℕ → ℕ → ℕ := fun x i => T^[i] x;
    let S : ℕ → ℕ → Prop := fun x n => Set.InjOn (X x) (Set.Iic n);
    let R : ℕ → ℕ → Prop := fun x n =>
      0 < x ∧ S x n ∧ max x (X x n) ≤ 4 * min x (X x n) ∧
      (∀ i : ℕ, i ≤ n → min x (X x n) ≤ X x i);
    let Pay : (ℕ → ℤ) → ℕ → ℕ → ℕ → Prop := fun v B x n =>
      2 * (n : ℤ) + v (X x n) ≤ v x + (B : ℤ);
    let Box : ℕ → ℕ → ℕ → Prop := fun H x n => 0 < x ∧ (∀ i : ℕ, i ≤ n → X x i ≤ H);
    let Small : ℕ → ℕ → Prop := fun H B =>
      ∃ v : ℕ → ℤ, (∀ u : ℕ, 0 < u → u ≤ H → |v u| ≤ 2 * (H : ℤ)) ∧
        (∀ x n : ℕ, R x n → Box H x n → Pay v B x n);
    let Prim : ℕ → ℕ → Prop := fun x p => 0 < x ∧ 0 < p ∧ X x p = x ∧ S x (p - 1);
    ∀ H B : ℕ, (Small H B ↔ (∀ x p : ℕ, Prim x p → Box H x (p - 1) → p ≤ B)))
~~~

</details>

## floor-global-extension

**A02　从各个有限窗口延伸到全域**　·　普通题，纸面推导待形式化　·　[原题导读](https://github.com/Esythium/goldbach-proofs/blob/67c479d65c0dc4366e07cb84175a23fd45e50431/research/proposals/collatz-round3-challenges/guides/escape.md#escape-floor-span) · [对应挑战](#floor-global-drift)

在正整数上，T 将偶数减半，把奇数 u 送到 (3u+1)/2。从 x 走 n≥0 步到 y，若含两端的各项互异，较小端 m 为全段最低点且较大端不超过 4m，就称此段合格。对整数 B≥0 称整值表 v 可行，若相关合格段均有 2n+v(y)≤v(x)+B。证明对每个 B，存在一张全正整数域的可行表，当且仅当每个 H≥0 各有一张 |v|≤2H 的表，对全在 [1,H] 内的合格段可行。再证存在某个 B 使全域可行当且仅当 F₃。F₃ 表示所有经正步数回到自身的正整数有共同上界。

**着手点与验收**

纸面推导先用最低点处的两段把所有周期长度限制在 B 以内。对尚未入圈者，标号可取首次入圈步数的两倍再加两倍圈长。对永不重复的轨道，按两条轨道能否在不同日期相遇来分组，选代表后用到共同点的日期差。证明该差与共同点选择无关。全域标号允许为负，不能对移动的窗口标号直接取极限。须在固定 B 下完成延伸并另证存在量词的等价，不能假定已排除逃逸。此归约留下寻找全域表的问题。允许正负标号可在无重复分量上处理无限延伸。

**Extending window labels at the same bound**

On positive integers T halves even u and sends odd u to (3u+1)/2. A segment from x to y in n≥0 steps qualifies if all n+1 terms are distinct, the smaller endpoint m is the minimum and the larger endpoint is at most 4m. At an integer B≥0 require 2n+v(y)≤v(x)+B. Prove that for each B a single integer function on all positive inputs works if and only if every integer H≥0 has its own labels |v|≤2H for qualifying segments contained in [1,H]. Also prove that existence of some B for the global requirement is equivalent to F₃. F₃ means that all positive periodic points have a common upper bound. 

The paper argument bounds periods by cutting at the minimum. Before entry use twice the sum of entry time and period. Group nonrepeating paths by eventual meeting, even on different dates. Label by twice the signed time difference to an orbit representative. Prove this is well defined. Do not assume escape is impossible or take a limit of moving label ranges. Formalize the fixed B extension and then the existential equivalence. Constructing a global table remains open. Signed labels can decrease indefinitely on a nonrepeating path.

<details><summary>Lean 4.36 · L-collatz-floor-global-extension</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun u => if u % 2 = 0 then u / 2 else (3 * u + 1) / 2;
    let X : ℕ → ℕ → ℕ := fun x i => T^[i] x;
    let S : ℕ → ℕ → Prop := fun x n => Set.InjOn (X x) (Set.Iic n);
    let R : ℕ → ℕ → Prop := fun x n =>
      0 < x ∧ S x n ∧ max x (X x n) ≤ 4 * min x (X x n) ∧
      (∀ i : ℕ, i ≤ n → min x (X x n) ≤ X x i);
    let Pay : (ℕ → ℤ) → ℕ → ℕ → ℕ → Prop := fun v B x n =>
      2 * (n : ℤ) + v (X x n) ≤ v x + (B : ℤ);
    let Box : ℕ → ℕ → ℕ → Prop := fun H x n => 0 < x ∧ (∀ i : ℕ, i ≤ n → X x i ≤ H);
    let Small : ℕ → ℕ → Prop := fun H B =>
      ∃ v : ℕ → ℤ, (∀ u : ℕ, 0 < u → u ≤ H → |v u| ≤ 2 * (H : ℤ)) ∧
        (∀ x n : ℕ, R x n → Box H x n → Pay v B x n);
    let Global : ℕ → Prop := fun B => ∃ v : ℕ → ℤ, ∀ x n : ℕ, R x n → Pay v B x n;
    let F : Prop := ∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → X x p = x → x ≤ M;
    ((∀ B : ℕ, (Global B ↔ (∀ H : ℕ, Small H B))) ∧ ((∃ B : ℕ, Global B) ↔ F)))
~~~

</details>

## fork-box-price

**A03　分叉点数决定会合误差的整数最优值**　·　普通题，纸面推导待形式化　·　[原题导读](https://github.com/Esythium/goldbach-proofs/blob/67c479d65c0dc4366e07cb84175a23fd45e50431/research/proposals/collatz-round3-challenges/guides/escape_plus.md#escape-fork-uniform)

在正整数上，T 将偶数减半，把奇数 u 送到 (3u+1)/2。在 [1,H] 内从 x,y 各走正步数，要求每支含两端各项互异，末点相同而倒数第二点不同。令 a,b 分别数各支的奇输入，不计末点。若一张整数表 0≤U≤2H 对全部这类会合都有 |a−b−U(x)+U(y)|≤B，称它可行。给定非负整数 H,B。对每个完整落在窗口内的本原圈，令 K 为一周奇步数，r 为圈上在窗口内至少有两个不同直接前驱的点数。证明存在可行表当且仅当每个 r>0 的这种圈均满足 K−⌊K/r⌋≤B。前驱本身可在圈外。

**着手点与验收**

已有纸面构造。将有两前驱的圈点按顺序排好，各取一个圈外前驱。相邻两前驱的两种会合给出相差 K 的有符号误差，把相邻项求和可得整数下界。反向把 K 分成 r 个尽量相等的整数，逐段解标号差，再把入圈前的费用接上。需处理 r=0、r=1、会合前已经相遇及无圈分量，并证明同一套整数标号都不超过 2H。只给实数松弛不能确定整误差。所得最优值用来区分两类奇步赋值。一支在会合时首次接触圈，另一支可能早已开始绕行。

**Optimal integer error from branching sites**

On positive integers T halves even u and sends odd u to (3u+1)/2. Two positive-length paths from x,y stay in [1,H], each with distinct terms, and meet with different penultimate points. Count odd inputs a,b excluding the ends. Integer labels 0≤U≤2H fit if |a−b−U(x)+U(y)|≤B for all these meetings. For integers H,B≥0 and each cycle wholly inside the window, let K count odd inputs in one least period and r count cycle vertices with at least two distinct immediate predecessors in the window. These predecessors may lie off the cycle. Prove labels exist exactly when K−⌊K/r⌋≤B for every such cycle with r>0.

A paper construction uses external predecessors at consecutive branching sites. Two meetings give signed errors differing by K. Sum around the cycle for the integer lower bound. For sufficiency split K as evenly as possible into r integers, solve label differences and extend back along trees. Include r=0, r=1, earlier meetings and acyclic components. A real relaxation misses the rounding. Prove a single integral table bounded by 2H. The optimum detects two types of odd steps. At a meeting on a cycle, one arm enters it for the first time.

<details><summary>Lean 4.36 · L-collatz-fork-box-price</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun u => if u % 2 = 0 then u / 2 else (3 * u + 1) / 2;
    let X : ℕ → ℕ → ℕ := fun x i => T^[i] x;
    let S : ℕ → ℕ → Prop := fun x n => Set.InjOn (X x) (Set.Iic n);
    let K : ℕ → ℕ → ℕ := fun x n => ((Finset.range n).filter (fun i => X x i % 2 = 1)).card;
    let Box : ℕ → ℕ → ℕ → Prop := fun H x n => 0 < x ∧ (∀ i : ℕ, i ≤ n → X x i ≤ H);
    let Fork : ℕ → ℕ → ℕ → ℕ → Prop := fun x y i j =>
      0 < i ∧ 0 < j ∧ S x i ∧ S y j ∧ X x i = X y j ∧ X x (i - 1) ≠ X y (j - 1);
    let Fit : ℕ → ℕ → Prop := fun H B =>
      ∃ u : ℕ → ℕ, (∀ x : ℕ, 0 < x → x ≤ H → u x ≤ 2 * H) ∧
        (∀ x y i j : ℕ, Box H x i → Box H y j → Fork x y i j →
          |(K x i : ℤ) - (K y j : ℤ) - (u x : ℤ) + (u y : ℤ)| ≤ (B : ℤ));
    let Prim : ℕ → ℕ → Prop := fun x p => 0 < x ∧ 0 < p ∧ X x p = x ∧ S x (p - 1);
    let r : ℕ → ℕ → ℕ → ℕ := fun H x p =>
      ((Finset.range p).filter (fun i =>
        ((Finset.Icc 1 H).filter (fun z => T z = X x i)).card ≥ 2)).card;
    ∀ H B : ℕ, (Fit H B ↔ (∀ x p : ℕ, Prim x p → Box H x (p - 1) →
      0 < r H x p → K x p ≤ B + K x p / r H x p)))
~~~

</details>

## fork-binary-gap

**A04　二值赋值何时恰好节省一个单位的误差**　·　普通题，纸面推导待形式化　·　[原题导读](https://github.com/Esythium/goldbach-proofs/blob/67c479d65c0dc4366e07cb84175a23fd45e50431/research/proposals/collatz-round3-challenges/guides/escape_plus.md#escape-fork-uniform) · [对应挑战](#fork-common-labels)

在正整数上，T 将偶数减半，把奇数 u 送到 (3u+1)/2。在 [1,H] 内从 x,y 各走正步数，要求每支含两端各项互异，末点相同而倒数第二点不同。令 a,b 分别数各支的奇输入，不计末点。若一张整数表 0≤U≤2H 对全部这类会合都有 |a−b−U(x)+U(y)|≤B，称它可行。证明对每个整数 B≥0，所有整数 H≥0 都各有可行表，当且仅当对每个正整数本原圈，一周奇步数 K 满足 K≤B，或 K=B+1 且整圈没有模 8 余 5 的点。再证存在某个这样的 B 当且仅当 F₃。F₃ 表示所有经正步数回到自身的正整数有共同上界。

**着手点与验收**

纸面推导用窗口公式 K−⌊K/r⌋，其中 r 是圈上有两个窗口内前驱的点数，r=0 时贡献为零。将窗口上限取至圈峰的两倍。在从奇数 u 到下一奇数的 a 步中，输出模 3 的余数交替，恰有 ⌈a/2⌉ 个点可有两前驱。把整圈的和与 K 比较，检查模 8 余 5 的作用。平凡圈在所有窗口的最优误差为零。必须先证指定 B 的准确边界，再证存在性等价。这里不要求排除任何二值圈。此处计的是输出点，末次回到首点也要计入。

**The one-unit saving for binary valuations**

On positive integers T halves even u and sends odd u to (3u+1)/2. Two positive-length paths from x,y stay in [1,H], each with distinct terms, and meet with different penultimate points. Count odd inputs a,b excluding the ends. Integer labels 0≤U≤2H fit if |a−b−U(x)+U(y)|≤B for all these meetings. Prove that at each integer B≥0 all integer windows H≥0 admit labels exactly when each positive cycle has K≤B odd steps per least period or has K=B+1 and avoids 5 modulo 8. Also prove that existence of such a B is equivalent to F₃. F₃ means that all positive periodic points have a common upper bound. 

Use the paper window price K−⌊K/r⌋ for r sites with two predecessors, taking zero at r=0. A window twice the peak sees every alternate predecessor. In a steps from an odd input to the next odd one, output residues alternate modulo 3, giving ⌈a/2⌉ such sites. Sum them and inspect residue 5 modulo 8. The trivial cycle costs zero. Formalize the sharp boundary at each B and the existence equivalence. Excluding binary cycles is a separate problem. Count outputs, including the final return to the initial vertex.

<details><summary>Lean 4.36 · L-collatz-fork-binary-gap</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun u => if u % 2 = 0 then u / 2 else (3 * u + 1) / 2;
    let X : ℕ → ℕ → ℕ := fun x i => T^[i] x;
    let S : ℕ → ℕ → Prop := fun x n => Set.InjOn (X x) (Set.Iic n);
    let K : ℕ → ℕ → ℕ := fun x n => ((Finset.range n).filter (fun i => X x i % 2 = 1)).card;
    let Box : ℕ → ℕ → ℕ → Prop := fun H x n => 0 < x ∧ (∀ i : ℕ, i ≤ n → X x i ≤ H);
    let Fork : ℕ → ℕ → ℕ → ℕ → Prop := fun x y i j =>
      0 < i ∧ 0 < j ∧ S x i ∧ S y j ∧ X x i = X y j ∧ X x (i - 1) ≠ X y (j - 1);
    let Fit : ℕ → ℕ → Prop := fun H B =>
      ∃ u : ℕ → ℕ, (∀ x : ℕ, 0 < x → x ≤ H → u x ≤ 2 * H) ∧
        (∀ x y i j : ℕ, Box H x i → Box H y j → Fork x y i j →
          |(K x i : ℤ) - (K y j : ℤ) - (u x : ℤ) + (u y : ℤ)| ≤ (B : ℤ));
    let Prim : ℕ → ℕ → Prop := fun x p => 0 < x ∧ 0 < p ∧ X x p = x ∧ S x (p - 1);
    let Easy : ℕ → ℕ → Prop := fun x p => ∀ i : ℕ, i < p → X x i % 8 ≠ 5;
    let F : Prop := ∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → X x p = x → x ≤ M;
    ((∀ B : ℕ, ((∀ H : ℕ, Fit H B) ↔
      (∀ x p : ℕ, Prim x p → K x p ≤ B ∨ (K x p = B + 1 ∧ Easy x p)))) ∧
      ((∃ B : ℕ, ∀ H : ℕ, Fit H B) ↔ F)))
~~~

</details>

## band-clipped-weight

**A05　一条互异轨道在所有高度上的截断倒数和**　·　普通题，纸面推导待形式化　·　[原题导读](https://github.com/Esythium/goldbach-proofs/blob/d85e26421826c4ab355f571fb1e00c24cccb9165/research/proposals/collatz-round3/guides/escape_extra.md#escape-high-error)

在正整数上，T 将偶数减半，把奇数 u 送到 (3u+1)/2。任取正整数 x 和非负整数 n,k，令 xᵢ=Tⁱx。假设 x₀ 到 xₙ 两两不同。证明从 i=0 到 n 的 min(1,2ᵏ/xᵢ) 之和不超过 420·(38637/20000)ᵏ，商按实数计算。两端均计入，xᵢ 可以高于 2ᵏ，轨道的总长度与最高值没有预设限制。常数必须同时适用于所有这样的 x,n,k。

**着手点与验收**

纸面证明沿用已验收的 escape-high-error 内部计数法。按前 k 步的奇输入数 w 分组，在 2ᵏ≤4·3ʷ 的组用权 (12/7)ʷ，其余组把日期向后移 k 步。末尾不足 k 步的项要另计。先证低于 2ᵏ 的日期数至多 7·(38637/20000)ᵏ，再将高处按二倍区间求和。结论要含终点且常数固定，不能丢掉高处的倒数尾项。它可统一处理访问次数和取整损失，给固定精度的相位读数提供输入。

**A clipped reciprocal bound on simple paths**

On positive integers T halves even u and sends odd u to (3u+1)/2. For every positive x and integers n,k≥0 let xᵢ=Tⁱx. Suppose all terms from time 0 through n are distinct. Prove that the sum of min(1,2ᵏ/xᵢ) from i=0 through n is at most 420·(38637/20000)ᵏ, using real division. Count both endpoints. Neither the duration nor the height of the trajectory is bounded in advance.

Adapt the counting argument in the accepted escape-high-error proof. Group by the number w of odd inputs in k steps. Use (12/7)ʷ when 2ᵏ≤4·3ʷ, and shift other dates by k, charging the last k separately. First bound visits below 2ᵏ by 7·(38637/20000)ᵏ. Then sum dyadic shells. Formalize the bound including the final point and all high terms. The resulting estimate controls both visits and rounding losses.

<details><summary>Lean 4.36 · L-collatz-band-clipped-weight</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun u => if u % 2 = 0 then u / 2 else (3 * u + 1) / 2;
    let X : ℕ → ℕ → ℕ := fun x i => T^[i] x;
    let S : ℕ → ℕ → Prop := fun x n => Set.InjOn (X x) (Set.Iic n);
    ∀ x n k : ℕ, 0 < x → S x n →
      (∑ i ∈ Finset.range (n + 1), min (1 : ℝ) ((2 : ℝ) ^ k / (X x i : ℝ))) ≤
        420 * ((38637 : ℝ) / 20000) ^ k)
~~~

</details>

## band-log-rounding

**A06　选取任意高处日期后的统一取整误差**　·　普通题，纸面推导待形式化　·　[原题导读](https://github.com/Esythium/goldbach-proofs/blob/d85e26421826c4ab355f571fb1e00c24cccb9165/research/proposals/collatz-round3/guides/escape_extra.md#escape-high-error)

在正整数上，T 将偶数减半，把奇数 u 送到 (3u+1)/2。令 xᵢ=Tⁱx，x₀ 至 xₙ 两两不同。取整数 h≥1 和任意日期集 I⊆{0,…,n}，只要求入选的 xᵢ≥h。记 ℓ=1+⌊log₂h⌋，s=h²⁰，Q 为对 I 求 ⌊s/(3xᵢ)⌋ 的和。证明对每个固定非负整数 q，ℓ^q·h·|∑ᵢ∈I ln(1+1/(3xᵢ))−Q/s| 在 h 趋于无穷时一致趋零。即给定 q 及 ε>0，起效高度只依赖它们，同时适用于所有 x,n,I。

**着手点与验收**

已写出双误差估计。先用截断倒数和在尺度 h²⁰ 控制所有小数部分，再在尺度 h 处理对数的一次近似误差。取 α=log₂(38637/20000)，乘 h 后两项分别有幂次 20α−19 和 α−1。第一项必须严格为负，直接把 α 换成 19/20 会失去所需余量。请证明任意选取日期和任意固定位数幂下的一致极限。按长度逐项累加取整误差不够。该结果让提升弧和首达弧使用同一个整数读数。未入选的日期允许低于 h。

**Uniform rounding on selected high dates**

On positive integers T halves even u and sends odd u to (3u+1)/2. Let xᵢ=Tⁱx be distinct for 0≤i≤n. For an integer h≥1 choose any set I of these dates with xᵢ≥h on I. Put ℓ=1+⌊log₂h⌋, s=h²⁰ and Q equal to the sum of ⌊s/(3xᵢ)⌋ over I. For every fixed integer q≥0 prove that ℓ^q h times the absolute difference between the sum of ln(1+1/(3xᵢ)) over I and Q/s tends to zero uniformly as h grows. The threshold for ε>0 may depend only on q and ε.

The paper bound has two errors. Apply clipped reciprocal sums at scale h²⁰ for fractional parts and at scale h for the linear approximation to the logarithm. With α=log₂(38637/20000), the powers after multiplying by h are 20α−19 and α−1. Rounding α up to 19/20 loses strict decay. Prove uniformity for every selected subset and fixed q. Charging each step independently gives a length dependence. The result supplies a common reading for lifted arcs and first hits. Unselected dates may lie below h.

<details><summary>Lean 4.36 · L-collatz-band-log-rounding</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun u => if u % 2 = 0 then u / 2 else (3 * u + 1) / 2;
    let X : ℕ → ℕ → ℕ := fun x i => T^[i] x;
    let S : ℕ → ℕ → Prop := fun x n => Set.InjOn (X x) (Set.Iic n);
    let L : ℕ → ℕ := fun h => Nat.log 2 h + 1;
    let err : ℕ → ℕ → Finset ℕ → ℝ := fun h x I =>
      (∑ i ∈ I, Real.log (1 + 1 / (3 * (X x i : ℝ)))) -
      ((∑ i ∈ I, h ^ 20 / (3 * X x i) : ℕ) : ℝ) / (h : ℝ) ^ 20;
    ∀ q : ℕ, ∀ ε : ℝ, 0 < ε → ∃ H : ℕ,
      ∀ h x n : ℕ, H ≤ h → 0 < h → 0 < x → S x n →
      ∀ I : Finset ℕ, (∀ i ∈ I, i ≤ n ∧ h ≤ X x i) →
        (L h : ℝ) ^ q * (h : ℝ) * |err h x I| ≤ ε)
~~~

</details>

## cross-window-test

**A07　双侧整数筛选后的回访判据**　·　普通题，纸面推导待形式化　·　[原题导读](https://github.com/Esythium/goldbach-proofs/blob/67c479d65c0dc4366e07cb84175a23fd45e50431/research/proposals/collatz-round3-challenges/guides/cross.md#cross-cutoff) · [对应挑战](#cross-sparse-followup)

在正整数上，T 将偶数减半，把奇数 u 送到 (3u+1)/2。对 d≥1，A 是使 2ᴬ>3ᵈ 的最小整数，J(d)=⌊d3ᵈ/(2ᴬ−3ᵈ)⌋，U(d)=⌊d3ᵈ/(3ᵈ−2^(A−1))⌋。R(n) 取 n+max{J(d)｜n<d≤2n} 与 max{U(d)｜1≤d≤2n} 的较大者。取 n≥1，xᵢ=Tⁱx。若前 n+1 项互异，较小端 m=min(x,xₙ) 为最低点，较大端≤2m 且 m≤R(n)，则入选。置 b=⌊m^(19/20)⌋，V 数 0≤j≤(n+1)b 时 xⱼ∈[m,2m] 的日期，续段允许重复。证明存在整数 N，使所有入选且 n≥N 的段均有 V≤b，当且仅当 F₃。F₃ 表示所有经正步数回到自身的正整数有共同上界。

**着手点与验收**

纸面证明从两端值固定时简单段长度唯一入手。若周期点有上界，长入选段的 m 终会超过它，再用互异轨道的严格小于 19/20 的访问指数。反向从圈最低点走到返回前一步，取奇步数 K 的最小严格大于 n 的倍数验证半径。可参考已验收的 cross-periodic。续段末日必须计入，否则按整周采样会少一次。请形式化这两个方向，不能假定原来的入选长度上界。独立证明回访界仍是另一项任务。两个端点方向都必须包含在内。

**A revisit criterion after the two-sided screen**

On positive integers T halves even u and sends odd u to (3u+1)/2. For d≥1 let A be least with 2ᴬ>3ᵈ. Put J(d)=⌊d3ᵈ/(2ᴬ−3ᵈ)⌋ and U(d)=⌊d3ᵈ/(3ᵈ−2^(A−1))⌋. Let R(n) be the larger of n+max J(d) over n<d≤2n and max U(d) over 1≤d≤2n. Write xᵢ=Tⁱx. Select n≥1 if the first n+1 terms are distinct, their minimum is m=min(x,xₙ), max(x,xₙ)≤2m and m≤R(n). For b=⌊m^(19/20)⌋ count dates 0≤j≤(n+1)b with xⱼ in [m,2m] as V, allowing later repeats. Prove that some integer N gives V≤b for every selection with n≥N if and only if F₃ holds. F₃ means that all positive periodic points have a common upper bound. 

The paper argument starts with uniqueness of simple length for fixed endpoints. Under F₃ large n forces m above all periodic points. Use a simple-visit exponent strictly below 19/20. Conversely cut at the minimum just before return and use the first multiple of the odd count K strictly above n, as in cross-periodic. Count the last date to catch one extra visit. Formalize both directions without assuming the original cutoff. Establishing the visit bound itself remains open. Allow either endpoint to be lower.

<details><summary>Lean 4.36 · L-collatz-cross-window-test</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun u => if u % 2 = 0 then u / 2 else (3 * u + 1) / 2;
    let X : ℕ → ℕ → ℕ := fun x i => T^[i] x;
    let S : ℕ → ℕ → Prop := fun x n => Set.InjOn (X x) (Set.Iic n);
    let b : ℕ → ℕ := fun h => (Finset.range (h + 1)).sup (fun j => if j ^ 20 ≤ h ^ 19 then j else 0);
    let A : ℕ → ℕ := fun d => Nat.log 2 (3 ^ d) + 1;
    let J : ℕ → ℕ := fun d => (d * 3 ^ d) / (2 ^ (A d) - 3 ^ d);
    let U : ℕ → ℕ := fun d => (d * 3 ^ d) / (3 ^ d - 2 ^ (A d - 1));
    let R : ℕ → ℕ := fun n =>
      max ((Finset.Ioc n (2 * n)).sup J + n) ((Finset.Icc 1 (2 * n)).sup U);
    let m : ℕ → ℕ → ℕ := fun x n => min x (X x n);
    let Q : ℕ → ℕ → Prop := fun x n =>
      0 < x ∧ 0 < n ∧ S x n ∧ (∀ i : ℕ, i ≤ n → m x n ≤ X x i) ∧
      max x (X x n) ≤ 2 * m x n ∧ m x n ≤ R n;
    let V : ℕ → ℕ → ℕ := fun x n =>
      ((Finset.range ((n + 1) * b (m x n) + 1)).filter
        (fun i => m x n ≤ X x i ∧ X x i ≤ 2 * m x n)).card;
    let Test : Prop := ∃ N : ℕ, ∀ x n : ℕ, Q x n → N ≤ n → V x n ≤ b (m x n);
    let F : Prop := ∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → X x p = x → x ≤ M;
    (Test ↔ F))
~~~

</details>

## peak-packing-test

**A08　峰高总预算恰好判别周期有限性**　·　普通题，纸面推导待形式化　·　[原题导读](https://github.com/Esythium/goldbach-proofs/blob/67c479d65c0dc4366e07cb84175a23fd45e50431/research/proposals/collatz-round3-challenges/guides/peak.md#peak-guard-height) · [对应挑战](#peak-guard-packing)

在正整数上，T 将偶数减半，把奇数 u 送到 (3u+1)/2。在长 t≥1 的段上，两端是不同且不被 3 整除的奇数 m,z，1<m<z，次序不限，2z≤3m+1，内部点均大于 z。L 数奇输入，P 为含两端及偶点的峰。要求存在自然数 a,d 满足 1≤d≤2L、3ᵈ<2ᵃ、2ᵃmᵈ≤(3m+1)ᵈ。从 1≤x≤H 出发，置 b=⌊H^(19/20)⌋，任取两两不交的半开日期区间 [i,i+t)，i+t≤b²。相应闭段均满足上述条件且 P≤H，段外不限高。证明存在一个正整数 c 使每个 H,x 和上述任意有限选取均有 ∑P¹⁹≤c∑L²⁰+H¹⁹b，当且仅当 F₃。F₃ 表示所有经正步数回到自身的正整数有共同上界。

**着手点与验收**

已有纸面归约。先按弧首是否已进入周期分类，利用简单段在 [1,H] 的访问数是 b 的小阶，控制首次入圈前的总成本。反向沿用 peak-two-lows，在最低和次低点之间取至少一半奇步的那条弧，以其峰为 H，每隔一周重复选取。证明圈长是 b 的小阶并估计取整损失。不得给两次选取之间的轨道补加高度限制。只用逐弧的旧强估计会漏掉必要方向。请完成双向推导，统一预算本身仍开放。区间可共用端点，奇步输入不能重复计费。

**An exact finiteness test by packed peak costs**

On positive integers T halves even u and sends odd u to (3u+1)/2. A segment of length t≥1 has odd endpoints 1<m<z in either order, neither divisible by 3, with 2z≤3m+1 and all interior values above z. Count odd inputs L and take the full peak P. Require integers a,d with 1≤d≤2L, 3ᵈ<2ᵃ and 2ᵃmᵈ≤(3m+1)ᵈ. From 1≤x≤H put b=⌊H^(19/20)⌋. Take disjoint half-open date intervals [i,i+t) with i+t≤b² whose closed paths qualify and have P≤H. No height cap outside. Prove that some positive integer c gives ∑P¹⁹≤c∑L²⁰+H¹⁹b for all H,x and finite selections exactly when F₃ holds. F₃ means that all positive periodic points have a common upper bound. 

The paper proof bounds preperiodic starts by o(b) visits to [1,H]. Conversely use peak-two-lows to choose an arc with at least half the odd steps. Set H to its peak and choose a copy every period. Prove that the period is o(b) and control the rounding. Do not cap the gaps. Assuming the old per-arc estimate misses necessity. Formalize both implications. The budget itself is open. Adjacent intervals may touch without double counting inputs.

<details><summary>Lean 4.36 · L-collatz-peak-packing-test</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun u => if u % 2 = 0 then u / 2 else (3 * u + 1) / 2;
    let X : ℕ → ℕ → ℕ := fun x i => T^[i] x;
    let K : ℕ → ℕ → ℕ := fun x n => ((Finset.range n).filter (fun i => X x i % 2 = 1)).card;
    let b : ℕ → ℕ := fun h => (Finset.range (h + 1)).sup (fun j => if j ^ 20 ≤ h ^ 19 then j else 0);
    let P : ℕ → ℕ → ℕ := fun x t => (Finset.range (t + 1)).sup (X x);
    let G : ℕ → ℕ → Prop := fun x t =>
      let y := X x t
      let m := min x y
      let z := max x y
      0 < t ∧ 1 < m ∧ x ≠ y ∧ x % 2 = 1 ∧ y % 2 = 1 ∧ x % 3 ≠ 0 ∧ y % 3 ≠ 0 ∧
      2 * z ≤ 3 * m + 1 ∧ (∀ i : ℕ, 0 < i → i < t → z < X x i) ∧
      (∃ a d : ℕ, 0 < d ∧ d ≤ 2 * K x t ∧ 3 ^ d < 2 ^ a ∧ 2 ^ a * m ^ d ≤ (3 * m + 1) ^ d);
    let Pack : ℕ → ℕ → Finset ℕ → (ℕ → ℕ) → Prop := fun H x I t =>
      (∀ i ∈ I, i + t i ≤ b H ^ 2 ∧ G (X x i) (t i) ∧ P (X x i) (t i) ≤ H) ∧
      (∀ i ∈ I, ∀ j ∈ I, i < j → i + t i ≤ j);
    let Budget : Prop := ∃ c : ℕ, 0 < c ∧ ∀ H x : ℕ, 0 < x → x ≤ H →
      ∀ (I : Finset ℕ) (t : ℕ → ℕ), Pack H x I t →
        (∑ i ∈ I, P (X x i) (t i) ^ 19) ≤
          c * (∑ i ∈ I, K (X x i) (t i) ^ 20) + H ^ 19 * b H;
    let F : Prop := ∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → X x p = x → x ≤ M;
    (Budget ↔ F))
~~~

</details>

## arc-lift-log-gap

**A09　一次整数求和留下的两档间隔**　·　普通题，纸面推导待形式化　·　[原题导读](https://github.com/Esythium/goldbach-proofs/blob/67c479d65c0dc4366e07cb84175a23fd45e50431/research/proposals/collatz-round3-challenges/guides/arc.md#arc-lift-record)

取 d≥1 和互异正奇数 x₀,…,x_d，满足 2^aᵢ·xᵢ₊₁=3xᵢ+1，其中 0≤i<d，aᵢ 为正整数，a₀≥3。令 A 为这些 aᵢ 的和。末点 y=x_d 严格最低，且 4y≤x₀≤5y。记 Q(s)=∑ᵢ₌₁ᵈ⌊s/(3xᵢ)⌋，Z(s)=y((A−2)ln2−d ln3−Q(s)/s)。证明对每个整数 s≥4dy 都有以下间隔。若 x₀=4y+1 则 Z(s)≤1/4，若 x₀≠4y+1 则 Z(s)>2/3。两种情况都包括 y=1。

**着手点与验收**

纸面证明先由首步得 x₀=4v+1 且 v 为奇数。将各步倍率相乘，把首点的校正换成末点的校正，主项为 y ln((3v+1)/(3y+1))。用互异性控制平方倒数和，再用 s 的下界控制取整，误差在 −1/9 和 1/4 之间。对 v>y 要利用至少相差 2，并可用 ln(1+t)≥2t/(2+t)。请验证全部精度和最小端点。此题给出一次读数的有限判别，尚不能直接把 s 换成与 d 无关的 y²⁰。

**A finite gap from one integer sum**

Let d≥1 and let distinct positive odd integers x₀,…,x_d satisfy 2^aᵢ·xᵢ₊₁=3xᵢ+1 for 0≤i<d, with positive integers aᵢ and a₀≥3. Let A be their exponent sum. The final y=x_d is the strict minimum and 4y≤x₀≤5y. Set Q(s)=∑ᵢ₌₁ᵈ⌊s/(3xᵢ)⌋ and Z(s)=y((A−2)ln2−d ln3−Q(s)/s). Prove the following for every integer s≥4dy, including y=1. If x₀=4y+1 then Z(s)≤1/4. If x₀ differs from 4y+1 then Z(s)>2/3.

Write x₀=4v+1 with v odd using the first step. The paper argument transfers the initial correction to the end, giving main term y ln((3v+1)/(3y+1)). Distinctness and rounding give error between −1/9 and 1/4. If v>y the gap is at least two. Use ln(1+t)≥2t/(2+t). Formalize all precisions and the smallest endpoint. This finite test alone cannot replace s by y²⁰ independent of d.

<details><summary>Lean 4.36 · L-collatz-arc-lift-log-gap</summary>

~~~lean
by
  classical
  exact (let D : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun d x a =>
      0 < d ∧ Set.InjOn x (Set.Iic d) ∧ (∀ i ≤ d, x i % 2 = 1) ∧
      (∀ i < d, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1) ∧
      (∀ i < d, x d < x i) ∧ 4 * x d ≤ x 0 ∧ x 0 ≤ 5 * x d ∧ 3 ≤ a 0;
    let A : ℕ → (ℕ → ℕ) → ℕ := fun d a => ∑ i ∈ Finset.range d, a i;
    let Q : ℕ → ℕ → (ℕ → ℕ) → ℕ := fun s d x =>
      ∑ i ∈ Finset.Icc 1 d, s / (3 * x i);
    let Z : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℝ := fun s d x a =>
      (x d : ℝ) * (((A d a : ℝ) - 2) * Real.log 2 - (d : ℝ) * Real.log 3 -
        (Q s d x : ℝ) / (s : ℝ));
    ∀ (d : ℕ) (x a : ℕ → ℕ), D d x a →
      ∀ s : ℕ, 4 * d * x d ≤ s →
        (x 0 = 4 * x d + 1 → Z s d x a ≤ 1 / 4) ∧
        (x 0 ≠ 4 * x d + 1 → 2 / 3 < Z s d x a))
~~~

</details>

## arc-lift-histogram

**A10　只按末点定精度的奇弧判据**　·　普通题，纸面推导待形式化　·　[原题导读](https://github.com/Esythium/goldbach-proofs/blob/67c479d65c0dc4366e07cb84175a23fd45e50431/research/proposals/collatz-round3-challenges/guides/arc.md#arc-lift-record) · [对应挑战](#arc-lift-low-sum)

取 d≥1 和互异正奇数 x₀,…,x_d，满足 2^aᵢ·xᵢ₊₁=3xᵢ+1，其中 0≤i<d，aᵢ 为正整数，a₀≥3。令 A 为这些 aᵢ 的和。末点 y=x_d 严格最低，且 4y≤x₀≤5y。记 Q(s)=∑ᵢ₌₁ᵈ⌊s/(3xᵢ)⌋，Z(s)=y((A−2)ln2−d ln3−Q(s)/s)。证明存在自然数 Y 使所有上述 y≥Y 的弧都有 Z(y²⁰)≥1，当且仅当 F₃。F₃ 表示所有经正步数回到自身的正整数有共同上界。在正整数上，T 将偶数减半，把奇数 u 送到 (3u+1)/2。

**着手点与验收**

纸面归约将奇步展开成快捷步。若展开后两个偶点相同，沿折半到下一奇点会违背互异性。对从第一到第 d 个输出的日期应用统一取整误差，读出 y ln((3v+1)/(3y+1))，其中 x₀=4v+1。把圈的最低奇点 y 改成 4y+1，会保留奇后继并增加两次除二。须核对新首点不会和原圈其余点重合，且无需假设 4d≤y¹⁹。请证明双向归约。最终的一致下界仍需独立研究。检查时把起点排除在求和外，同时把最低点计入。

**A lift test at endpoint precision**

Let d≥1 and let distinct positive odd integers x₀,…,x_d satisfy 2^aᵢ·xᵢ₊₁=3xᵢ+1 for 0≤i<d, with positive integers aᵢ and a₀≥3. Let A be their exponent sum. The final y=x_d is the strict minimum and 4y≤x₀≤5y. Set Q(s)=∑ᵢ₌₁ᵈ⌊s/(3xᵢ)⌋ and Z(s)=y((A−2)ln2−d ln3−Q(s)/s). Prove that some natural Y gives Z(y²⁰)≥1 on every such arc with y≥Y if and only if F₃ holds. F₃ means that all positive periodic points have a common upper bound. On positive integers T halves even u and sends odd u to (3u+1)/2. 

Expand to shortcut steps. Repeated even values would give repeated odd successors. Apply uniform rounding on dates of outputs 1 through d to recover y ln((3v+1)/(3y+1)) up to vanishing error, where x₀=4v+1. Replacing a cycle minimum y by 4y+1 preserves its odd successor and adds two halvings. Check distinctness of this new first point. Do not assume 4d≤y¹⁹. Formalize both directions of the paper reduction. The eventual bound is open. Exclude the start from the sum and include the minimum.

<details><summary>Lean 4.36 · L-collatz-arc-lift-histogram</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun u => if u % 2 = 0 then u / 2 else (3 * u + 1) / 2;
    let X : ℕ → ℕ → ℕ := fun x i => T^[i] x;
    let D : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun d x a =>
      0 < d ∧ Set.InjOn x (Set.Iic d) ∧ (∀ i ≤ d, x i % 2 = 1) ∧
      (∀ i < d, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1) ∧
      (∀ i < d, x d < x i) ∧ 4 * x d ≤ x 0 ∧ x 0 ≤ 5 * x d ∧ 3 ≤ a 0;
    let A : ℕ → (ℕ → ℕ) → ℕ := fun d a => ∑ i ∈ Finset.range d, a i;
    let Q : ℕ → ℕ → (ℕ → ℕ) → ℕ := fun s d x =>
      ∑ i ∈ Finset.Icc 1 d, s / (3 * x i);
    let Z : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℝ := fun s d x a =>
      (x d : ℝ) * (((A d a : ℝ) - 2) * Real.log 2 - (d : ℝ) * Real.log 3 -
        (Q s d x : ℝ) / (s : ℝ));
    let Gap : Prop := ∃ Y : ℕ, ∀ (d : ℕ) (x a : ℕ → ℕ), D d x a → Y ≤ x d →
      1 ≤ Z (x d ^ 20) d x a;
    let F : Prop := ∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → X x p = x → x ≤ M;
    (Gap ↔ F))
~~~

</details>

## bridge-side-mass

**A11　总权中每个非零错位的二阶贡献**　·　普通题，纸面推导待形式化　·　[原题导读](https://github.com/Esythium/goldbach-proofs/blob/67c479d65c0dc4366e07cb84175a23fd45e50431/research/proposals/collatz-round3-challenges/guides/bridge.md#bridge-vanishing)

在正整数上，T 将偶数减半，把奇数 u 送到 (3u+1)/2。取 h≥3 且 h≡3 模 4。对自然数 t 和任意非负整数值函数 a，记录奇数 h<x<2h 经 1≤n≤t 步到 h 且此前均高于 h 的 (x,n)。令 O 为该段含两端的奇值集，K=|O|，ℓ=1+⌊log₂h⌋。记 Z(s)=h(K ln3+(∑ᵤ∈O⌊s/(3u)⌋)/s−a(x)ln2)，M 为全部记录的 1/(1+16ℓ²Z(h²⁰)²) 之和。称 a(x)=n+1 为匹配。置 J=(3h+1−2x)/4，C 数匹配且 J=0 的记录，D 为匹配且 J≠0 的记录的 1/J² 之和。证明当 h 趋于无穷时，ℓ²(M−C)−9D/256 关于 t 和 a 一致趋零。

**着手点与验收**

纸面推导从末点额外走一步，将相位与 h ln((3h+1)/(2x)) 比较。先把错配项分出，其次检查零层误差乘 ℓ² 后仍消失。对固定非零 J，相位主项趋于 4J/3，得到系数 9/256。利用每个有符号 J 至多一条记录和平方倒数尾界，才能对全体 t,a 一致。可沿用 bridge-tail-sieve 的分层做法，旧取整精度不能直接给出二阶系数。请证明完整余项估计，它将区分总权趋零的两个速度。

**The second-order mass of each offset**

On positive integers T halves even u and sends odd u to (3u+1)/2. For h≥3 congruent to 3 mod 4, record odd h<x<2h reaching h at 1≤n≤t with all earlier values above h. Let O be the odd values including both ends, K=|O| and ℓ=1+⌊log₂h⌋. Set Z(s)=h(K ln3+(∑ᵤ∈O⌊s/(3u)⌋)/s−a(x)ln2). Sum 1/(1+16ℓ²Z(h²⁰)²) over records to get M. Call a(x)=n+1 a match. Let J=(3h+1−2x)/4. Count matches with J=0 as C and sum 1/J² over nonzero matched offsets as D. Prove ℓ²(M−C)−9D/256 tends to zero as h grows, uniformly over integers t≥0 and functions a with nonnegative integer values.

Take one extra step and compare phase to h ln((3h+1)/(2x)). Separate mismatches and control the zero level after multiplying by ℓ². Each fixed nonzero J has main phase 4J/3, giving 9/256. Each signed offset occurs at most once. Use a summable inverse-square tail for uniformity in t,a. The layering of bridge-tail-sieve helps but the old precision misses the coefficient. Prove the full paper expansion to distinguish two vanishing rates.

<details><summary>Lean 4.36 · L-collatz-bridge-side-mass</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun u => if u % 2 = 0 then u / 2 else (3 * u + 1) / 2;
    let X : ℕ → ℕ → ℕ := fun x i => T^[i] x;
    let L : ℕ → ℕ := fun h => Nat.log 2 h + 1;
    let Arc : ℕ → ℕ → ℕ → Prop := fun h x n =>
      h < x ∧ x < 2 * h ∧ x % 2 = 1 ∧ 0 < n ∧ X x n = h ∧ (∀ i < n, h < X x i);
    let R : ℕ → ℕ → Finset (ℕ × ℕ) := fun h t =>
      ((Finset.Ioo h (2 * h)).product (Finset.Icc 1 t)).filter (fun z => Arc h z.1 z.2);
    let O : ℕ × ℕ → Finset ℕ := fun z =>
      (Finset.range (z.2 + 1)).filter (fun i => X z.1 i % 2 = 1);
    let Z : ℕ → (ℕ → ℕ) → ℕ × ℕ → ℝ := fun h a z =>
      let s := h ^ 20
      let q := ∑ i ∈ O z, s / (3 * X z.1 i)
      (h : ℝ) * (((O z).card : ℝ) * Real.log 3 + (q : ℝ) / (s : ℝ) -
        (a z.1 : ℝ) * Real.log 2);
    let M : ℕ → ℕ → (ℕ → ℕ) → ℝ := fun h t a =>
      ∑ z ∈ R h t, 1 / (1 + 16 * ((L h : ℝ) * Z h a z) ^ 2);
    let Van : (ℕ → ℕ → (ℕ → ℕ) → ℝ) → Prop := fun f =>
      ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, ∀ h : ℕ, H ≤ h → 3 ≤ h → h % 4 = 3 →
        ∀ (t : ℕ) (a : ℕ → ℕ), f h t a ≤ ε;
    let J : ℕ → ℕ → ℝ := fun h x => (3 * (h : ℝ) + 1 - 2 * (x : ℝ)) / 4;
    let C : ℕ → ℕ → (ℕ → ℕ) → ℕ := fun h t a =>
      ((R h t).filter (fun z => a z.1 = z.2 + 1 ∧ J h z.1 = 0)).card;
    let D : ℕ → ℕ → (ℕ → ℕ) → ℝ := fun h t a =>
      ∑ z ∈ (R h t).filter (fun z => a z.1 = z.2 + 1 ∧ J h z.1 ≠ 0),
        1 / (J h z.1) ^ 2;
    (Van (fun h t a => |(L h : ℝ) ^ 2 * (M h t a - (C h t a : ℝ)) - (9 / 256) * D h t a|)))
~~~

</details>

## bridge-two-rates

**A12　同一张表中分离周期有限与旧总权消失**　·　普通题，纸面推导待形式化　·　[原题导读](https://github.com/Esythium/goldbach-proofs/blob/67c479d65c0dc4366e07cb84175a23fd45e50431/research/proposals/collatz-round3-challenges/guides/bridge.md#bridge-vanishing) · [对应挑战](#bridge-low-mass)

在正整数上，T 将偶数减半，把奇数 u 送到 (3u+1)/2。取 h≥3 且 h≡3 模 4。对自然数 t 和任意非负整数值函数 a，记录奇数 h<x<2h 经 1≤n≤t 步到 h 且此前均高于 h 的 (x,n)。令 O 为该段含两端的奇值集，K=|O|，ℓ=1+⌊log₂h⌋。记 Z(s)=h(K ln3+(∑ᵤ∈O⌊s/(3u)⌋)/s−a(x)ln2)，M 为全部记录的 1/(1+16ℓ²Z(h²⁰)²) 之和。另令 M₀ 为逐条取 s=8Kh 后的 1/(1+16Z(s)²) 之和。证明 M 趋零当且仅当 F₃，且 ℓ²M 趋零当且仅当 M₀ 趋零。所有极限均在 h 趋于无穷时对 t,a 一致。F₃ 表示所有经正步数回到自身的正整数有共同上界。

**着手点与验收**

已有纸面推导。按 J=(3h+1−2x)/4 分层，用总权展开区分零层与固定非零层。对原精度 8Kh，取整和线性化误差方向相反，乘 h 后总误差至多 1/8。对比每个固定层的正下界与可求和的尾界。注意可选 a(x)=n+1，因为固定 h,x 只有一次首达。要求两个双向结论。只证旧权小于 1/2 的判据并未比较两种速度。这里没有断言 F₃ 能排除固定非零层，也没有证明它不能排除。起效高度不得依赖截断时刻。

**Two rates separate two finiteness tests**

On positive integers T halves even u and sends odd u to (3u+1)/2. For h≥3 congruent to 3 mod 4, record odd h<x<2h reaching h at 1≤n≤t with all earlier values above h. Let O be the odd values including both ends, K=|O| and ℓ=1+⌊log₂h⌋. Set Z(s)=h(K ln3+(∑ᵤ∈O⌊s/(3u)⌋)/s−a(x)ln2). Sum 1/(1+16ℓ²Z(h²⁰)²) over records to get M. Let M₀ sum 1/(1+16Z(8Kh)²) with K taken per record. Prove M tends to zero exactly under F₃ and ℓ²M tends to zero exactly when M₀ does. All limits are as h grows, uniform in integers t≥0 and functions a with nonnegative integer values. F₃ means that all positive periodic points have a common upper bound. 

Use the mass expansion by J=(3h+1−2x)/4 to separate the central level and fixed nonzero levels. At precision 8Kh rounding and linearization have opposite signs, giving error at most 1/8 after scaling. Compare fixed-level lower bounds with a summable tail. Each x has one first hit so a(x)=n+1 is available. Prove both equivalences. The old cutoff at 1/2 does not compare rates. No strict logical separation is claimed. Keep thresholds independent of the cutoffs.

<details><summary>Lean 4.36 · L-collatz-bridge-two-rates</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun u => if u % 2 = 0 then u / 2 else (3 * u + 1) / 2;
    let X : ℕ → ℕ → ℕ := fun x i => T^[i] x;
    let L : ℕ → ℕ := fun h => Nat.log 2 h + 1;
    let Arc : ℕ → ℕ → ℕ → Prop := fun h x n =>
      h < x ∧ x < 2 * h ∧ x % 2 = 1 ∧ 0 < n ∧ X x n = h ∧ (∀ i < n, h < X x i);
    let R : ℕ → ℕ → Finset (ℕ × ℕ) := fun h t =>
      ((Finset.Ioo h (2 * h)).product (Finset.Icc 1 t)).filter (fun z => Arc h z.1 z.2);
    let O : ℕ × ℕ → Finset ℕ := fun z =>
      (Finset.range (z.2 + 1)).filter (fun i => X z.1 i % 2 = 1);
    let Z : ℕ → (ℕ → ℕ) → ℕ × ℕ → ℝ := fun h a z =>
      let s := h ^ 20
      let q := ∑ i ∈ O z, s / (3 * X z.1 i)
      (h : ℝ) * (((O z).card : ℝ) * Real.log 3 + (q : ℝ) / (s : ℝ) -
        (a z.1 : ℝ) * Real.log 2);
    let M : ℕ → ℕ → (ℕ → ℕ) → ℝ := fun h t a =>
      ∑ z ∈ R h t, 1 / (1 + 16 * ((L h : ℝ) * Z h a z) ^ 2);
    let Van : (ℕ → ℕ → (ℕ → ℕ) → ℝ) → Prop := fun f =>
      ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, ∀ h : ℕ, H ≤ h → 3 ≤ h → h % 4 = 3 →
        ∀ (t : ℕ) (a : ℕ → ℕ), f h t a ≤ ε;
    let M₀ : ℕ → ℕ → (ℕ → ℕ) → ℝ := fun h t a =>
      ∑ z ∈ R h t,
        let k := (O z).card
        let s := 8 * k * h
        let q := ∑ i ∈ O z, s / (3 * X z.1 i)
        let d := (h : ℝ) * ((k : ℝ) * Real.log 3 + (q : ℝ) / (s : ℝ) - (a z.1 : ℝ) * Real.log 2)
        1 / (1 + 16 * d ^ 2);
    let F : Prop := ∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → X x p = x → x ≤ M;
    ((Van M ↔ F) ∧ (Van (fun h t a => (L h : ℝ) ^ 2 * M h t a) ↔ Van M₀)))
~~~

</details>

## floor-global-drift

**B01　一张整数表能否同时控制所有最低端弧**　·　挑战题，开放　·　[原题导读](https://github.com/Esythium/goldbach-proofs/blob/67c479d65c0dc4366e07cb84175a23fd45e50431/research/proposals/collatz-round3-challenges/guides/escape.md#escape-floor-span) · [对应归约](#floor-global-extension)

开放问题，真值未知。在正整数上，T 将偶数减半，把奇数 u 送到 (3u+1)/2。从 x 走 n≥0 步到 y，若含两端的各项互异，较小端 m 为全段最低点且较大端不超过 4m，就称此段合格。能否选择一个非负整数 B 和一张定义在所有正整数上的整值表 v，使所有合格段同时满足 2n+v(y)≤v(x)+B？表的值可正可负，无统一幅度限制。中间高度不限，较小端可在任一侧。表与常数均不能随段改变。

**着手点与验收**

开放问题，真值未知。从有限窗口的差分约束开始，按端点次序整理路径。纸面归约表明最小常数等于窗口内最长的本原周期，再用不同日期的相遇作全域延伸。宜尝试直接从轨道的算术信息构造标号。窗口上限到 128 的检查只出现平凡圈，逐窗各取不同常数不足。正解需一张全域表和一个常数。反驳需对每个 B 排除所有整值表，可给最优常数无界的窗口族。按上述归约，正解证明 F₃，否证推翻 F₃。单条极长开弧无法否证。平凡圈已经要求 B 至少为 2。

**One time potential for all qualifying segments**

Open problem, truth unknown. On positive integers T halves even u and sends odd u to (3u+1)/2. A segment from x to y in n≥0 steps qualifies if all n+1 terms are distinct, the smaller endpoint m is the minimum and the larger endpoint is at most 4m. Is there one integer B≥0 and a single integer function v on all positive inputs such that 2n+v(y)≤v(x)+B on every qualifying segment? The labels may have either sign with no size limit. Either endpoint can be the minimum. Intermediate heights are unrestricted.

Open problem, truth unknown. Start with finite difference constraints or try labels derived from arithmetic data. A paper reduction identifies the least window bound with the longest primitive period and extends a common bound by meeting times. Windows through 128 only see the trivial cycle. Different bounds per window do not suffice. A single global table and bound prove F₃. To refute F₃ here, rule out every table for each B, for instance by unbounded window optima. One long open segment cannot do this. The trivial cycle forces B≥2.

<details><summary>Lean 4.36 · L-collatz-floor-global-drift</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun u => if u % 2 = 0 then u / 2 else (3 * u + 1) / 2;
    let X : ℕ → ℕ → ℕ := fun x i => T^[i] x;
    let S : ℕ → ℕ → Prop := fun x n => Set.InjOn (X x) (Set.Iic n);
    let R : ℕ → ℕ → Prop := fun x n =>
      0 < x ∧ S x n ∧ max x (X x n) ≤ 4 * min x (X x n) ∧
      (∀ i : ℕ, i ≤ n → min x (X x n) ≤ X x i);
    let Pay : (ℕ → ℤ) → ℕ → ℕ → ℕ → Prop := fun v B x n =>
      2 * (n : ℤ) + v (X x n) ≤ v x + (B : ℤ);
    let Global : ℕ → Prop := fun B => ∃ v : ℕ → ℤ, ∀ x n : ℕ, R x n → Pay v B x n;
    ∃ B : ℕ, Global B)
~~~

</details>

## fork-common-labels

**B02　所有会合对能否共享一张校正表**　·　挑战题，开放　·　[原题导读](https://github.com/Esythium/goldbach-proofs/blob/67c479d65c0dc4366e07cb84175a23fd45e50431/research/proposals/collatz-round3-challenges/guides/escape_plus.md#escape-fork-uniform) · [对应归约](#fork-binary-gap)

开放问题，真值未知。在正整数上，T 将偶数减半，把奇数 u 送到 (3u+1)/2。在 [1,H] 内从 x,y 各走正步数，要求每支含两端各项互异，末点相同而倒数第二点不同。令 a,b 分别数各支的奇输入，不计末点。若一张整数表 0≤U≤2H 对全部这类会合都有 |a−b−U(x)+U(y)|≤B，称它可行。是否存在一个非负整数 B，使每个非负整数 H 都各有一张可行表？这张表可以依赖 H，不能按起点对或会合点重选。允许两支曾在更早的日期相遇。

**着手点与验收**

开放问题，真值未知。可用整数差分约束研究同一对起点在不同地点会合的费用，再寻找兼容所有起点对的校正。纸面归约给出全窗口误差与 F₃ 等价，模 8 避开 5 的本原圈恰少付一单位。小函数图检验支持取整公式，不能产生统一 B。证明须给出所有 H 共用的误差界，反驳须使最小可行误差无界。前者证明 F₃，后者推翻 F₃。只发现未校正的奇步差很大，或只构造每对起点各自的表，均未解决这个共同约束。平凡圈本身不迫使误差为正。

**Simultaneous calibration of all meetings**

Open problem, truth unknown. On positive integers T halves even u and sends odd u to (3u+1)/2. Two positive-length paths from x,y stay in [1,H], each with distinct terms, and meet with different penultimate points. Count odd inputs a,b excluding the ends. Integer labels 0≤U≤2H fit if |a−b−U(x)+U(y)|≤B for all these meetings. Is there a single integer B≥0 such that for every integer H≥0 some table fits? Labels may depend on H but cannot be chosen separately for different pairs or meeting sites. Earlier meetings are allowed.

Open problem, truth unknown. Compare meeting sites for the same starts, then solve the integer difference constraints jointly. A paper reduction gives equivalence to F₃, with one unit saved for cycles avoiding 5 modulo 8. Small graphs support the rounding law but give no uniform B. A bound valid in every window proves F₃. Unbounded optimal errors refute F₃. Large raw discrepancies and tables chosen for one pair at a time do not decide simultaneous feasibility. The trivial cycle alone costs zero.

<details><summary>Lean 4.36 · L-collatz-fork-common-labels</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun u => if u % 2 = 0 then u / 2 else (3 * u + 1) / 2;
    let X : ℕ → ℕ → ℕ := fun x i => T^[i] x;
    let S : ℕ → ℕ → Prop := fun x n => Set.InjOn (X x) (Set.Iic n);
    let K : ℕ → ℕ → ℕ := fun x n => ((Finset.range n).filter (fun i => X x i % 2 = 1)).card;
    let Box : ℕ → ℕ → ℕ → Prop := fun H x n => 0 < x ∧ (∀ i : ℕ, i ≤ n → X x i ≤ H);
    let Fork : ℕ → ℕ → ℕ → ℕ → Prop := fun x y i j =>
      0 < i ∧ 0 < j ∧ S x i ∧ S y j ∧ X x i = X y j ∧ X x (i - 1) ≠ X y (j - 1);
    let Fit : ℕ → ℕ → Prop := fun H B =>
      ∃ u : ℕ → ℕ, (∀ x : ℕ, 0 < x → x ≤ H → u x ≤ 2 * H) ∧
        (∀ x y i j : ℕ, Box H x i → Box H y j → Fork x y i j →
          |(K x i : ℤ) - (K y j : ℤ) - (u x : ℤ) + (u y : ℤ)| ≤ (B : ℤ));
    ∃ B : ℕ, ∀ H : ℕ, Fit H B)
~~~

</details>

## cross-sparse-followup

**B03　入选长段及续段的低带回访界**　·　挑战题，开放　·　[原题导读](https://github.com/Esythium/goldbach-proofs/blob/67c479d65c0dc4366e07cb84175a23fd45e50431/research/proposals/collatz-round3-challenges/guides/cross.md#cross-cutoff) · [对应归约](#cross-window-test)

开放问题，真值未知。在正整数上，T 将偶数减半，把奇数 u 送到 (3u+1)/2。对 d≥1，A 是使 2ᴬ>3ᵈ 的最小整数，J(d)=⌊d3ᵈ/(2ᴬ−3ᵈ)⌋，U(d)=⌊d3ᵈ/(3ᵈ−2^(A−1))⌋。R(n) 取 n+max{J(d)｜n<d≤2n} 与 max{U(d)｜1≤d≤2n} 的较大者。取 n≥1，xᵢ=Tⁱx。若前 n+1 项互异，较小端 m=min(x,xₙ) 为最低点，较大端≤2m 且 m≤R(n)，则入选。置 b=⌊m^(19/20)⌋，V 数 0≤j≤(n+1)b 时 xⱼ∈[m,2m] 的日期，续段允许重复。是否存在统一自然数 N，使每个入选且 n≥N 的段都满足 V≤b？

**着手点与验收**

开放问题，真值未知。固定 n 只需枚举 x≤2R(n)。可先分离互异前缀与后续重复访问，用奇偶字计数限制前者。n 从 1 至 32 共有 1258 条入选段，10 条超界，其中 n=9 时 x=7 和 9 均超界。故 N 至少为 10，但有限枚举不决定是否存在 N。正解要求所有充分长入选段的回访上界，反例必须在任意大的 n 上有 V>b。由双侧筛选和继续观察的纸面归约，两者分别证明或推翻 F₃。只发现入选长度无界仍不够。

**Sparse continuation after a screened segment**

Open problem, truth unknown. On positive integers T halves even u and sends odd u to (3u+1)/2. For d≥1 let A be least with 2ᴬ>3ᵈ. Put J(d)=⌊d3ᵈ/(2ᴬ−3ᵈ)⌋ and U(d)=⌊d3ᵈ/(3ᵈ−2^(A−1))⌋. Let R(n) be the larger of n+max J(d) over n<d≤2n and max U(d) over 1≤d≤2n. Write xᵢ=Tⁱx. Select n≥1 if the first n+1 terms are distinct, their minimum is m=min(x,xₙ), max(x,xₙ)≤2m and m≤R(n). For b=⌊m^(19/20)⌋ count dates 0≤j≤(n+1)b with xⱼ in [m,2m] as V, allowing later repeats. Is there a single natural N giving V≤b in every selection with n≥N?

Open problem, truth unknown. At each n only x≤2R(n) need be checked. Separate the simple prefix by parity counts and study later visits. For n=1 through 32, ten of 1258 selections exceed the bound, including x=7 and 9 at n=9. Hence N must be at least 10. A uniform eventual bound proves F₃ by the paper revisit reduction. Violations V>b at arbitrarily large n refute F₃. Neither a finite search nor unbounded selected lengths alone decide the question.

<details><summary>Lean 4.36 · L-collatz-cross-sparse-followup</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun u => if u % 2 = 0 then u / 2 else (3 * u + 1) / 2;
    let X : ℕ → ℕ → ℕ := fun x i => T^[i] x;
    let S : ℕ → ℕ → Prop := fun x n => Set.InjOn (X x) (Set.Iic n);
    let b : ℕ → ℕ := fun h => (Finset.range (h + 1)).sup (fun j => if j ^ 20 ≤ h ^ 19 then j else 0);
    let A : ℕ → ℕ := fun d => Nat.log 2 (3 ^ d) + 1;
    let J : ℕ → ℕ := fun d => (d * 3 ^ d) / (2 ^ (A d) - 3 ^ d);
    let U : ℕ → ℕ := fun d => (d * 3 ^ d) / (3 ^ d - 2 ^ (A d - 1));
    let R : ℕ → ℕ := fun n =>
      max ((Finset.Ioc n (2 * n)).sup J + n) ((Finset.Icc 1 (2 * n)).sup U);
    let m : ℕ → ℕ → ℕ := fun x n => min x (X x n);
    let Q : ℕ → ℕ → Prop := fun x n =>
      0 < x ∧ 0 < n ∧ S x n ∧ (∀ i : ℕ, i ≤ n → m x n ≤ X x i) ∧
      max x (X x n) ≤ 2 * m x n ∧ m x n ≤ R n;
    let V : ℕ → ℕ → ℕ := fun x n =>
      ((Finset.range ((n + 1) * b (m x n) + 1)).filter
        (fun i => m x n ≤ X x i ∧ X x i ≤ 2 * m x n)).card;
    let Test : Prop := ∃ N : ℕ, ∀ x n : ℕ, Q x n → N ≤ n → V x n ≤ b (m x n);
    Test)
~~~

</details>

## peak-guard-packing

**B04　有限观察期内的峰高总预算**　·　挑战题，开放　·　[原题导读](https://github.com/Esythium/goldbach-proofs/blob/67c479d65c0dc4366e07cb84175a23fd45e50431/research/proposals/collatz-round3-challenges/guides/peak.md#peak-guard-height) · [对应归约](#peak-packing-test)

开放问题，真值未知。在正整数上，T 将偶数减半，把奇数 u 送到 (3u+1)/2。在长 t≥1 的段上，两端是不同且不被 3 整除的奇数 m,z，1<m<z，次序不限，2z≤3m+1，内部点均大于 z。L 数奇输入，P 为含两端及偶点的峰。要求存在自然数 a,d 满足 1≤d≤2L、3ᵈ<2ᵃ、2ᵃmᵈ≤(3m+1)ᵈ。从 1≤x≤H 出发，置 b=⌊H^(19/20)⌋，任取两两不交的半开日期区间 [i,i+t)，i+t≤b²。相应闭段均满足上述条件且 P≤H，段外不限高。是否存在统一正整数 c，使所有 H,x 和每个这样的有限选取都满足 ∑P¹⁹≤c∑L²⁰+H¹⁹b？

**着手点与验收**

开放问题，真值未知。固定 c,H 后可给每个区间赋权 P¹⁹−cL²⁰，用加权区间选择递推求最大总和。先用分母筛选缩小候选弧，再控制相隔很远的弧能否连续出现。起点 871 到 797 的一条弧违反 c=1 的逐段界，单条弧仍在新余量内。正解须给全部窗口共用的 c，反驳须对每个 c 给出超过余量的合法区间族。按两低点与重复选弧的纸面归约，分别会证明或推翻 F₃。固定 c 的反例只给常数下界。观察期从原始起点开始。

**A shared allowance for guarded peaks**

Open problem, truth unknown. On positive integers T halves even u and sends odd u to (3u+1)/2. A segment of length t≥1 has odd endpoints 1<m<z in either order, neither divisible by 3, with 2z≤3m+1 and all interior values above z. Count odd inputs L and take the full peak P. Require integers a,d with 1≤d≤2L, 3ᵈ<2ᵃ and 2ᵃmᵈ≤(3m+1)ᵈ. From 1≤x≤H put b=⌊H^(19/20)⌋. Take disjoint half-open date intervals [i,i+t) with i+t≤b² whose closed paths qualify and have P≤H. No height cap outside. Does a single positive integer c give ∑P¹⁹≤c∑L²⁰+H¹⁹b for all H,x and all finite selections?

Open problem, truth unknown. For fixed c,H try weighted interval scheduling with weight P¹⁹−cL²⁰. Filter by the denominator condition, then study well-separated repetitions. The arc 871 to 797 violates the old per-arc bound at c=1, yet one arc fits the new allowance. A common c proves F₃ by the paper reduction using two low points and repeated arcs. A legal excess for every c refutes F₃. An excess for a single c gives only a lower bound. The horizon starts at the initial input.

<details><summary>Lean 4.36 · L-collatz-peak-guard-packing</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun u => if u % 2 = 0 then u / 2 else (3 * u + 1) / 2;
    let X : ℕ → ℕ → ℕ := fun x i => T^[i] x;
    let K : ℕ → ℕ → ℕ := fun x n => ((Finset.range n).filter (fun i => X x i % 2 = 1)).card;
    let b : ℕ → ℕ := fun h => (Finset.range (h + 1)).sup (fun j => if j ^ 20 ≤ h ^ 19 then j else 0);
    let P : ℕ → ℕ → ℕ := fun x t => (Finset.range (t + 1)).sup (X x);
    let G : ℕ → ℕ → Prop := fun x t =>
      let y := X x t
      let m := min x y
      let z := max x y
      0 < t ∧ 1 < m ∧ x ≠ y ∧ x % 2 = 1 ∧ y % 2 = 1 ∧ x % 3 ≠ 0 ∧ y % 3 ≠ 0 ∧
      2 * z ≤ 3 * m + 1 ∧ (∀ i : ℕ, 0 < i → i < t → z < X x i) ∧
      (∃ a d : ℕ, 0 < d ∧ d ≤ 2 * K x t ∧ 3 ^ d < 2 ^ a ∧ 2 ^ a * m ^ d ≤ (3 * m + 1) ^ d);
    let Pack : ℕ → ℕ → Finset ℕ → (ℕ → ℕ) → Prop := fun H x I t =>
      (∀ i ∈ I, i + t i ≤ b H ^ 2 ∧ G (X x i) (t i) ∧ P (X x i) (t i) ≤ H) ∧
      (∀ i ∈ I, ∀ j ∈ I, i < j → i + t i ≤ j);
    let Budget : Prop := ∃ c : ℕ, 0 < c ∧ ∀ H x : ℕ, 0 < x → x ≤ H →
      ∀ (I : Finset ℕ) (t : ℕ → ℕ), Pack H x I t →
        (∑ i ∈ I, P (X x i) (t i) ^ 19) ≤
          c * (∑ i ∈ I, K (X x i) (t i) ^ 20) + H ^ 19 * b H;
    Budget)
~~~

</details>

## arc-lift-low-sum

**B05　不看高处次序的提升弧下界**　·　挑战题，开放　·　[原题导读](https://github.com/Esythium/goldbach-proofs/blob/67c479d65c0dc4366e07cb84175a23fd45e50431/research/proposals/collatz-round3-challenges/guides/arc.md#arc-lift-record) · [对应归约](#arc-lift-histogram)

开放问题，真值未知。取 d≥1 和互异正奇数 x₀,…,x_d，满足 2^aᵢ·xᵢ₊₁=3xᵢ+1，其中 0≤i<d，aᵢ 为正整数，a₀≥3。令 A 为这些 aᵢ 的和。末点 y=x_d 严格最低，且 4y≤x₀≤5y。记 Q(s)=∑ᵢ₌₁ᵈ⌊s/(3xᵢ)⌋，Z(s)=y((A−2)ln2−d ln3−Q(s)/s)。是否存在一个与弧及 d 无关的自然数 Y，使 y≥Y 时总有 Z(y²⁰)≥1？求和从第一个输出开始，含末点。没有额外峰高或长度条件。

**着手点与验收**

开放问题，真值未知。可先按相同的 y,d,A 分组，尝试对仅由低处奇点给出的 Q 求上界。统一取整与首点提升的纸面归约将此题接到 F₃。起点不超过 100 万的 15432 条合格弧中，旧不等式有 5 条违例，新读数只见 5 到 1 低于门槛。该例说明不能从 Y=1 起算。正解须给出不依赖步数的阈值，可推出 F₃。反解须有 y 无界的真弧满足 Z(y²⁰)<1，可推翻 F₃。固定长度的估计及有限例外均不够。

**An order-free lower bound for lifted arcs**

Open problem, truth unknown. Let d≥1 and let distinct positive odd integers x₀,…,x_d satisfy 2^aᵢ·xᵢ₊₁=3xᵢ+1 for 0≤i<d, with positive integers aᵢ and a₀≥3. Let A be their exponent sum. The final y=x_d is the strict minimum and 4y≤x₀≤5y. Set Q(s)=∑ᵢ₌₁ᵈ⌊s/(3xᵢ)⌋ and Z(s)=y((A−2)ln2−d ln3−Q(s)/s). Is there a single natural Y independent of the arc and d such that Z(y²⁰)≥1 whenever y≥Y? The sum starts at the first output and includes the last. There is no extra height or length restriction.

Open problem, truth unknown. Group by y,d,A and try upper bounds on Q using low odd values. A paper reduction uses uniform rounding and the lifted start. Among 15432 qualifying arcs starting at most one million, five violate the old inequality. Only 5 to 1 misses the new threshold, ruling out Y=1. A bound independent of length proves F₃. Genuine violations with unbounded y refute F₃. A fixed length or finitely many exceptions cannot decide this.

<details><summary>Lean 4.36 · L-collatz-arc-lift-low-sum</summary>

~~~lean
by
  classical
  exact (let D : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun d x a =>
      0 < d ∧ Set.InjOn x (Set.Iic d) ∧ (∀ i ≤ d, x i % 2 = 1) ∧
      (∀ i < d, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1) ∧
      (∀ i < d, x d < x i) ∧ 4 * x d ≤ x 0 ∧ x 0 ≤ 5 * x d ∧ 3 ≤ a 0;
    let A : ℕ → (ℕ → ℕ) → ℕ := fun d a => ∑ i ∈ Finset.range d, a i;
    let Q : ℕ → ℕ → (ℕ → ℕ) → ℕ := fun s d x =>
      ∑ i ∈ Finset.Icc 1 d, s / (3 * x i);
    let Z : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℝ := fun s d x a =>
      (x d : ℝ) * (((A d a : ℝ) - 2) * Real.log 2 - (d : ℝ) * Real.log 3 -
        (Q s d x : ℝ) / (s : ℝ));
    let Gap : Prop := ∃ Y : ℕ, ∀ (d : ℕ) (x a : ℕ → ℕ), D d x a → Y ≤ x d →
      1 ≤ Z (x d ^ 20) d x a;
    Gap)
~~~

</details>

## bridge-low-mass

**B06　末点决定精度时的首达相位总权**　·　挑战题，开放　·　[原题导读](https://github.com/Esythium/goldbach-proofs/blob/67c479d65c0dc4366e07cb84175a23fd45e50431/research/proposals/collatz-round3-challenges/guides/bridge.md#bridge-vanishing) · [对应归约](#bridge-two-rates)

开放问题，真值未知。在正整数上，T 将偶数减半，把奇数 u 送到 (3u+1)/2。取 h≥3 且 h≡3 模 4。对自然数 t 和任意非负整数值函数 a，记录奇数 h<x<2h 经 1≤n≤t 步到 h 且此前均高于 h 的 (x,n)。令 O 为该段含两端的奇值集，K=|O|，ℓ=1+⌊log₂h⌋。记 Z(s)=h(K ln3+(∑ᵤ∈O⌊s/(3u)⌋)/s−a(x)ln2)，M 为全部记录的 1/(1+16ℓ²Z(h²⁰)²) 之和。是否对每个实数 ε>0 存在自然数 H，使每个允许的 h≥H 和所有 t,a 都有 M≤ε？

**着手点与验收**

开放问题，真值未知。可从总权展开中的低高度计数入手，尝试直接在整数读数上排除相位集中。位数因子会压低固定非零错位的贡献。h 到 16383 的 4075 条记录中有正负单位错位，不能简单删去这些记录。纸面双速度归约给出 M 一致趋零等价于 F₃。正解须对全部截断和函数一致。反驳须固定 ε>0，在任意大的 h 上选到 t,a 使 M>ε，这会推翻 F₃。只否定乘 ℓ² 后的消失速度还不够。固定一个截断也不足。

**First-hit phase mass at endpoint precision**

Open problem, truth unknown. On positive integers T halves even u and sends odd u to (3u+1)/2. For h≥3 congruent to 3 mod 4, record odd h<x<2h reaching h at 1≤n≤t with all earlier values above h. Let O be the odd values including both ends, K=|O| and ℓ=1+⌊log₂h⌋. Set Z(s)=h(K ln3+(∑ᵤ∈O⌊s/(3u)⌋)/s−a(x)ln2). Sum 1/(1+16ℓ²Z(h²⁰)²) over records to get M. For every real ε>0 is there a natural H such that M≤ε for every allowed h≥H, every integer t≥0 and every function a with nonnegative integer values?

Open problem, truth unknown. Try excluding concentration using the integer counts in the mass expansion. The bit length suppresses fixed nonzero offsets. Among 4075 records through h=16383 both unit signs occur. The paper two-rate reduction identifies uniform vanishing of M with F₃. Prove it for all cutoffs and functions. To refute F₃ here, fix ε>0 and attain M>ε at arbitrarily large h with suitable t,a. Failure of the faster ℓ²M rate alone is insufficient. A fixed cutoff is insufficient.

<details><summary>Lean 4.36 · L-collatz-bridge-low-mass</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun u => if u % 2 = 0 then u / 2 else (3 * u + 1) / 2;
    let X : ℕ → ℕ → ℕ := fun x i => T^[i] x;
    let L : ℕ → ℕ := fun h => Nat.log 2 h + 1;
    let Arc : ℕ → ℕ → ℕ → Prop := fun h x n =>
      h < x ∧ x < 2 * h ∧ x % 2 = 1 ∧ 0 < n ∧ X x n = h ∧ (∀ i < n, h < X x i);
    let R : ℕ → ℕ → Finset (ℕ × ℕ) := fun h t =>
      ((Finset.Ioo h (2 * h)).product (Finset.Icc 1 t)).filter (fun z => Arc h z.1 z.2);
    let O : ℕ × ℕ → Finset ℕ := fun z =>
      (Finset.range (z.2 + 1)).filter (fun i => X z.1 i % 2 = 1);
    let Z : ℕ → (ℕ → ℕ) → ℕ × ℕ → ℝ := fun h a z =>
      let s := h ^ 20
      let q := ∑ i ∈ O z, s / (3 * X z.1 i)
      (h : ℝ) * (((O z).card : ℝ) * Real.log 3 + (q : ℝ) / (s : ℝ) -
        (a z.1 : ℝ) * Real.log 2);
    let M : ℕ → ℕ → (ℕ → ℕ) → ℝ := fun h t a =>
      ∑ z ∈ R h t, 1 / (1 + 16 * ((L h : ℝ) * Z h a z) ^ 2);
    let Van : (ℕ → ℕ → (ℕ → ℕ) → ℝ) → Prop := fun f =>
      ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, ∀ h : ℕ, H ≤ h → 3 ≤ h → h % 4 = 3 →
        ∀ (t : ℕ) (a : ℕ → ℕ), f h t a ≤ ε;
    Van M)
~~~

</details>
