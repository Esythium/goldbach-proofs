# 首入计数的二进制前缀与稀疏对角判据

[全辑索引](../README.md) · [首入计数的平均判据、前缀比较与终点覆盖](census_plus.md)

本页列出数学题面和研究提示。折叠的 Lean 部分是需要证明的命题类型。条件定理只证明显式前提下的结论。

- [把任意终点权重移入指定二进制前缀](#census-prefix-transfer)　数学推导
- [每段只查一行、每行只查一个奇前缀的 F₃ 判据](#census-sparse-cutoff)　等价定理
- [两行前缀计数给出有限尺度的峰高界](#census-two-rows)　数学推导

## 统一约定

自然数含 0。$T(2u)=u$，$T(2u+1)=3u+2$，$T^0x=x$。第 $n$ 行是整数区间 $I_n=[2^n,2^{n+1})$。$W_n(x)$ 是 $0\le i<n$ 且 $T^ix$ 奇的时刻集，$K_n(x)=|W_n(x)|$。字是这 n 个时刻的奇偶记录。低位条件 $x\equiv b\bmod 2^h$ 中总取 $0\le b<2^h$，它固定头 h 位奇偶字。称其为前缀。奇前缀要求 b 奇。

$P_r(z)$ 表示 $z>0$ 且存在 $1\le p\le r$ 满足 $T^pz=z$。记
$$
 Y_r(y)=P_r(T^2 y)\land\neg P_r(Ty),\qquad
 A(n,r)=\#\{x\in I_n:Y_r(T^n x)\}.
$$
故 A 数第 n+2 步首次进入周期至多 r 的圈的起点。周期点的前向像仍是周期点。若 Ty 有正返回时间 b，而 $T^2y$ 有正返回时间 a，则施加 $T^{b-1}$ 可知 Ty 也有返回时间 a。因此 $Y_r$ 随 r 单调。首次进入平凡圈 $\{1,2\}$ 的上述终点只能是 8，因为圈外前驱为 4，而 4 的唯一前驱为 8。下述终点带排除了 8。

以 $H_r$ 记 $[3,6^r]$ 内满足 $P_r$ 的最大点，空集取 0。写 $D_r=\lfloor\log_3(4H_r)\rfloor$，零处规定为 0。公开的 scale-envelope 给出所有非平凡周期点在相应上限下均受 $H_r$ 控制，$D_r\le2r$。因此 H 单调。公开的 scale-profile 给出
$$
 0<d=D_r,\quad 12d\le n \quad\Longrightarrow\quad
 n^d\le A(n,r)(4d)^d .
$$
另一已证输入是 scale-index 取 $g(j)=\ln j$ 后与 scale-cutoff 的合用。因 $\ln(j/\ln j)/\ln j\to1$，F₃ 等价于
$$
 \limsup_{j\to\infty}\frac{\ln(1+H_j)}{\ln j}\le\frac{20}{19},
$$
也等价于全行条件 $\limsup_{j\to\infty}\ln 3\cdot\ln(1+A(j,j))/(\ln j)^2\le20/19$。以上为等价关系，临界估计仍待求证。

给定行长 $n\ge h$，$C(n,h,b,r)$ 在 $A(n,r)$ 中再要求前缀 $(h,b)$。对 $t\ge2$，设 $J_t=9^t$、$h_t=J_t-3^{t+1}$，合格 b 是 $0\le b<2^{h_t}$ 中满足 $b$ 为奇数且 $K_{h_t}(b)=t$ 的数。记
$$
 R(t,b)=C(J_t,h_t,b,J_t),\qquad
 F(t,b)=(t+2)(3^t)^{t+1}(1+R(t,b)).
$$
一条合格前缀固定了绝大多数低位。自由位置只剩 $3^{t+1}$ 个。选择行和前缀都允许依赖 ε 和 u。

## 字与终点的换算

给定长度 n 的字，模 $2^n$ 恰有一个起点类对应它，故在 $I_n$ 中恰有一个代表。归纳时从长度 h 增加一位，把起点加上 $2^h$ 可保持先前各位而把第 h 步的值增加一个奇数 $3^{K_h}$，因此两个提升各给一种奇偶。更一般地，
$$
 T^h(b+2^h v)=T^h b+3^{K_h(b)}v .
$$
这可沿共同的奇偶字逐步展开。若完整字有 k 个奇位，$k=0$ 时终点为 1。$k>0$ 时终点属于第 k 层，即开带 $3^k<y<2\cdot3^k$ 中不被 3 整除的整数。确切地，写 $x=2^n+b$，$T^n b<3^k$ 可按字长归纳，每增一位将前段低位再加 0 或 $2^{n-1}$，输入小于 $2\cdot 3^{K_{n-1}}$，两种分支都保持所需严格上界。若有奇位则 b 正，故 $T^n b>0$。最后一个奇输入的像为模 3 的单位，随后的减半保持单位性。不同层互不相交。

对固定单位终点 y，$C_y(m;h,b)$ 数第 h+m 行从指定前缀出发、终点恰为 y 的起点。令 $\ell=K_h(b)$、$B=T^h b$。若目标层 $k=\ell+d>0$，后段必须有 d 个奇位。依次记其相对位置为 $0\le a_1<\cdots<a_d<m$。后段同余式为
$$
 2^m y\equiv3^d B+\sum_{i=1}^{d}3^{d-i}2^{a_i}\pmod{3^k}.
$$
这是完整迭代展开的必要条件。它也充分，因为每条字在该行有唯一代表，真实终点与 y 同层，同余即可判等。对 $k\ge1$ 记 $q_k=2\cdot3^{k-1}$，另记 $q_0=1$。2 模 $3^k$ 的阶为 $q_k$，理由是 $4^{3^j}-1$ 恰含 $j+1$ 个因子 3，由三次展开归纳即得。故任意连续 $q_k$ 个指数的 2 幂遍历所有单位。

## 可核对的公开输入

- [首入计数、字与终点的公开路线](https://github.com/Esythium/goldbach-proofs/blob/7c9445915fd4044de47845618328794ee011cdc7/research/proposals/collatz-recurrence/routes/return.md)。
- [ScaleProfile 证明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/2b9b77d724b3a4a169b738ed2b951c1f2e83d11d/lean/Conjectures/Collatz/ScaleProfile.lean#L439) 及同一项目的 ScaleEnvelope、ScaleIndex。
- [ScaleCutoff 证明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/80dab5e3ff1a7f1837028a3a8a55880a4e5fbf44/lean/Conjectures/Collatz/ScaleCutoff.lean#L280)。
- [Carl 的 ReturnFilteredNewton 证明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/862dd1626100004732f18f7c818809e52faa929d/lean/Conjectures/Collatz/ReturnFilteredNewton.lean#L403)。

以下各节中，binom 表示二项式系数，ln 是自然对数。若需要引用别节，按标题中的标识查找。

## census-prefix-transfer

**把任意终点权重移入指定二进制前缀**　数学推导　[L-collatz-census-prefix-transfer](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-census-prefix-transfer)

在自然数上，T 对偶数减半，对奇数取 (3x+1)/2。记 Iₙ=[2ⁿ,2ⁿ⁺¹)，Kₙ(x) 数前 n 个输入 x,…,Tⁿ⁻¹x 中的奇数，K₀=0。给定 n,h≥0 和 0≤b&lt;2ʰ，令 ℓ=Kₕ(b)、N=n+h+2·3^ℓ。任取自然数值函数 w。对 Iₙ 中满足 Kₙ(x)&gt;ℓ 的起点求和 w(Tⁿx)，结果至多为对 [2ᴺ,2ᴺ⁺¹) 中模 2ʰ 余 b 的起点 z 求和 w(Tᴺz) 所得数的二项式系数 C(n,ℓ+1) 倍。

<details><summary>English statement and starting points</summary>

On natural numbers T halves even inputs and sends odd x to (3x+1)/2. Let Iₙ=[2ⁿ,2ⁿ⁺¹) and let Kₙ(x) count the odd inputs among the first n steps from x, including step zero when n&gt;0. Given n,h≥0 and 0≤b&lt;2ʰ, put ℓ=Kₕ(b) and N=n+h+2·3^ℓ. For any function w from natural numbers to natural numbers, the sum of w(Tⁿx) over x in Iₙ with Kₙ(x)&gt;ℓ is at most C(n,ℓ+1) times the sum of w(Tᴺz) over z in [2ᴺ,2ᴺ⁺¹) congruent to b modulo 2ʰ, where C denotes a binomial coefficient.

Start from the parity-word bijection and the open band for endpoints. Record the first ℓ+1 odd positions, rewrite the part ending at the last recorded position using the prescribed prefix and one adjustable odd slot, then copy the tail. Align the intermediate residues modulo a power of three. Prove endpoint equality and injectivity in each group. A counterexample to the factor could use a weight supported at a single endpoint. First-entry indicator weights control all high layers from one prefix. Low layers still need a separate bound.

</details>

**如何着手**　可从奇偶字双射和终点开带开始。记录原字前 ℓ+1 个奇位，改写至最后一个记录位为止的部分，插入指定前缀和一个位置待定的奇位。先对齐中间点的三进同余，再把余字抄到底。交付需证明终点相等及每组单射，若质疑常数可先用单点权重找反例。对首入事件取指示函数，就能从一个前缀的计数控制整行的高奇数层。低层还须单独计入。

**纸面推导**

记 q=2·3^ℓ。若 n≤ℓ 则左边为空。否则按旧字的前 ℓ+1 个奇位组成的集合 S 分组，写 a=1+max S，y=T^a x。第 a−1 个输入为奇数，所以 3∤y。令 B=T^h b。选择唯一的 0≤e<q 使
$$
2^{q+a}y\equiv 3B+2^e \pmod {3^{\ell+1}}.
$$
右边待匹配的差是单位，故 e 存在唯一。取长度 N 的新字，先抄 b 的 h 位奇偶，再在 q+a 位中只令第 e 位为奇，最后原样抄 x 自第 a 位起的 n−a 位。由奇偶字双射得 z∈I_N，且 z≡b (mod 2^h)。

设 y′=T^{h+q+a}z。因 T^h z≡B (mod 3^ℓ)，展开单个奇位得 y′≡y (mod 3^{ℓ+1})。若余字有 f 个奇位，共同的仿射展开给出
$$
2^{n-a}(T^N z-T^n x)=3^f(y'-y).
$$
两终点差被 3^{ℓ+1+f} 整除。两条完整字的奇位数均为 ℓ+1+f，所以两终点在同一开带，带宽恰为该模数，故相等。在每个固定 S 内，从 z 的后缀以及 S 可恢复旧字，进而恢复 x。每组权重和至多等于新筛选的总和。S 最多有 binom(n,ℓ+1) 种。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); let K : ℕ → ℕ → ℕ := fun n x => (W n x).card; ∀ n h b : ℕ, b < 2 ^ h → ∀ w : ℕ → ℕ, let l := K h b; let N := n + h + 2 * 3 ^ l; (∑ x ∈ (I n).filter (fun x => l < K n x), w (Tn n x)) ≤ Nat.choose n (l + 1) * (∑ z ∈ (I N).filter (fun z => z % (2 ^ h) = b), w (Tn N z)))
~~~

</details>

## census-sparse-cutoff

**每段只查一行、每行只查一个奇前缀的 F₃ 判据**　等价定理　[L-collatz-census-sparse-cutoff](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-census-sparse-cutoff)

在自然数上，T 对偶数减半，对奇数取 (3x+1)/2。记 Iₙ=[2ⁿ,2ⁿ⁺¹)，Kₙ(x) 数前 n 个输入 x,…,Tⁿ⁻¹x 中的奇数，K₀=0。对 t≥2 取 J=9ᵗ，h=J−3ᵗ⁺¹。称 0≤b&lt;2ʰ 合格，若 b 为奇数且 Kₕ(b)=t。令 R(t,b) 数 [2ᴶ,2ᴶ⁺¹) 中模 2ʰ 等于 b、在第 J+2 步首次进入周期至多 J 的正整数圈的起点。证明正周期点存在统一上界与下面的计数条件等价。对每个实数 ε&gt;0，所有充分大的整数 u 都允许某个整数 t∈[u,2u] 和某个合格 b 使 ln(1+R(t,b))≤(1/19+ε)t² ln 3。

<details><summary>English statement and starting points</summary>

On natural numbers T halves even inputs and sends odd x to (3x+1)/2. Let Iₙ=[2ⁿ,2ⁿ⁺¹) and let Kₙ(x) count the odd inputs among the first n steps from x, including step zero when n&gt;0. For t≥2 put J=9ᵗ and h=J−3ᵗ⁺¹. A residue 0≤b&lt;2ʰ is eligible if it is odd and Kₕ(b)=t. Let R(t,b) count x in [2ᴶ,2ᴶ⁺¹) congruent to b modulo 2ʰ whose first entry into a positive cycle of period at most J is at step J+2. Prove that the existence of a uniform bound on all positive periodic points is equivalent to the following condition. For every real ε&gt;0 and every sufficiently large integer u, some integer t in [u,2u] and some eligible b satisfy ln(1+R(t,b))≤(1/19+ε)t² ln 3.

The full-row first-entry criterion already relates counts to periodic peaks. Transfer row 3ᵗ with period cap 9ᵗ to R(t,b). A second sample from [2t+3,4t+6] should first bound the logarithm of the peak by a quadratic in t. Then recover the critical constant at the first sample. Supply both implications or a genuine counterexample to one of them. Samples may depend on ε. An estimate at one fixed row does not yield uniform control. The equivalence leaves its counting condition to be proved independently.

</details>

**如何着手**　已有全行首入计数与周期峰高的判据。先用规定低位的转移把第 3ᵗ 行、周期上限 9ᵗ 的计数压到 R(t,b)。另从 [2t+3,4t+6] 选一行，先证明峰高的对数至多为 t 的二次量级，再回到第一行提取临界常数。须交付两个方向，若反驳应指出哪个方向有真反例。抽样行依赖 ε，固定一行的估计无法给出统一结论。此题只建等价桥，右侧仍待独立求证。

**纸面推导**

若 F₃ 成立，取正周期点统一上界 B。Y_J(y) 蕴含 y≤4B，因为每步至少保留一半。合格 b 强制至少 t 个奇位，终点大于 3^t，故充分大时 R(t,b)=0。每个 t≥2 都有 h_t≥t。头 t 位全奇、其后全偶的字对应唯一模 2^{h_t} 的奇剩余类，故可取 t=u。

反向固定 ε>0，对每个充分大的 u 选一个成功的 (t,b)，再以 2t+3 为起点选成功的 (s,b′)，所以 2t+3≤s≤4t+6。用下文 census-two-rows 中的 F、E。对 v=t,s 和各自选中的 c，
$$
\ln F(v,c)\le (20/19+\varepsilon+o(1))v^2\ln 3 .
$$
这里 (v+1)v ln 3 的首项贡献 1。故 d=D_{9^t}≤E(s,b′)=O_ε(t²)，最终 12E(s,b′)≤3^t。再用该题的第二式，d>0 时
$$
d(t\ln3-\ln(4d))\le\ln F(t,b).
$$
由 ln(4d)=O_ε(ln t) 得 d≤(20/19+ε+o(1))t，d=0 时也成立。

对任意大整数 j，取 u=⌈log₉ j⌉。有 j≤9^t、t≤2u≤log₃ j+2。H 随上限单调，因而 ln(1+H_j)≤d ln3+O(1)。先取上极限再令 ε 降至零，得到 ln(1+H_j)/ln j 的上极限至多 20/19。公开的 scale-index 取 g(j)=ln j，由 ln(j/ln j)/ln j→1 得到 scale-cutoff 右侧，再由后者的已证等价性得 F₃。两个外部定理的用途只在这一方向的最后一步。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); let K : ℕ → ℕ → ℕ := fun n x => (W n x).card; let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => (Tn a y : ℕ) = y)).card); let Y : ℕ → ℕ → Bool := fun r y : ℕ => P r (Tn 2 y) && !(P r (T y)); let C : ℕ → ℕ → ℕ → ℕ → ℕ := fun n h b r => ((I n).filter (fun x => x % (2 ^ h) = b ∧ Y r (Tn n x) = true)).card; let J : ℕ → ℕ := fun t => 9 ^ t; let h : ℕ → ℕ := fun t => J t - 3 ^ (t + 1); let V : ℕ → ℕ → Prop := fun t b => b < 2 ^ (h t) ∧ b % 2 = 1 ∧ K (h t) b = t; let R : ℕ → ℕ → ℕ := fun t b => C (J t) (h t) b (J t); ((∃ B : ℕ, ∀ x p : ℕ, 1 ≤ x → 0 < p → Tn p x = x → x ≤ B) ↔ (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ u : ℕ, N ≤ u → ∃ t b : ℕ, u ≤ t ∧ t ≤ 2 * u ∧ V t b ∧ Real.log (1 + (R t b : ℝ)) ≤ ((1 : ℝ) / 19 + ε) * (t : ℝ) ^ 2 * Real.log 3)))
~~~

</details>

## census-two-rows

**两行前缀计数给出有限尺度的峰高界**　数学推导　[L-collatz-census-two-rows](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-census-two-rows)

在自然数上，T 对偶数减半，对奇数取 (3x+1)/2。记 Iₙ=[2ⁿ,2ⁿ⁺¹)，Kₙ(x) 数前 n 个输入 x,…,Tⁿ⁻¹x 中的奇数，K₀=0。对 t≥2 取 J=9ᵗ，h=J−3ᵗ⁺¹。称 0≤b&lt;2ʰ 合格，若 b 为奇数且 Kₕ(b)=t。令 R(t,b) 数 [2ᴶ,2ᴶ⁺¹) 中模 2ʰ 等于 b、在第 J+2 步首次进入周期至多 J 的正整数圈的起点。取 t≥2、s≥2t+3 和各自行的合格 b、c。取 H 为 [3,6^(9ᵗ)] 内周期至多 9ᵗ 的点的最大值，空集取 0。记 d=⌊log₃(4H)⌋，对零取 0。置 F(v,a)=(v+2)(3ᵛ)^(v+1)(1+R(v,a))，E=⌊log₃F(s,c)⌋。证明 d≤E，且当 12E≤3ᵗ 时 (3ᵗ)ᵈ≤F(t,b)(4d)ᵈ。约定 0⁰=1。

<details><summary>English statement and starting points</summary>

On natural numbers T halves even inputs and sends odd x to (3x+1)/2. Let Iₙ=[2ⁿ,2ⁿ⁺¹) and let Kₙ(x) count the odd inputs among the first n steps from x, including step zero when n&gt;0. For t≥2 put J=9ᵗ and h=J−3ᵗ⁺¹. A residue 0≤b&lt;2ʰ is eligible if it is odd and Kₕ(b)=t. Let R(t,b) count x in [2ᴶ,2ᴶ⁺¹) congruent to b modulo 2ʰ whose first entry into a positive cycle of period at most J is at step J+2. Take t≥2, s≥2t+3 and eligible residues b and c at these rows. Let H be the largest periodic point in [3,6^(9ᵗ)] with period at most 9ᵗ, or zero for an empty set. Set d=⌊log₃(4H)⌋, taking zero if H=0. Put F(v,a)=(v+2)(3ᵛ)^(v+1)(1+R(v,a)) and E=⌊log₃F(s,c)⌋. Prove d≤E and, if 12E≤3ᵗ, then (3ᵗ)ᵈ≤F(t,b)(4d)ᵈ. Use 0⁰=1.

The known full-row lower bound needs a row length at least twelve times the peak layer. Transfer the high layers of row 3ˢ into prefix c and allow period cap 9ˢ for the upper count. Use the coarse peak bound to justify the first application. Prove the first bound unconditionally and the second under its stated hypothesis. A counterexample to the second must satisfy that hypothesis. These are finite-scale bounds. Uniform control across rows is still needed for boundedness of all periodic points.

</details>

**如何着手**　已有全行计数下界要求行长至少是峰高层数的 12 倍。先把第 3ˢ 行的高奇数层搬入 c 的前缀，将早期周期上限增至 9ˢ，再用峰高的粗界。证明需给出无条件的第一界和带条件的第二界，若反驳第二界需同时检查其前提。这里只估计有限范围的峰，尚需跨行的上界才能推出周期点整体有界。

**纸面推导**

对 v=t 或 s 及相应合格 a（即 b 或 c），令 n=3^v，r=9^v。按奇偶字双射，K_n≤v 的起点数至多 (v+1)n^v。census-prefix-transfer 对权重 1_{Y_r} 给出其余首入起点数至多 binom(n,v+1)R(v,a)，因为 n+h_v+2·3^v=r。相加得 A(3^v,9^v)≤F(v,a)。

若 d=0，两结论由 F≥1 即得。否则 scale-envelope 给出 d≤2·9^t，故 12d≤24·9^t≤3^s。scale-profile 与 Y 的单调性给出
$$
3^d\le (3^s/(4d))^d\le A(3^s,9^t)\le A(3^s,9^s)\le F(s,c).
$$
所以 d≤E。现在 12E≤3^t 时，较短一行也满足 12d≤3^t，直接用 scale-profile 得 (3^t)^d≤A(3^t,9^t)(4d)^d≤F(t,b)(4d)^d。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); let K : ℕ → ℕ → ℕ := fun n x => (W n x).card; let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => (Tn a y : ℕ) = y)).card); let Y : ℕ → ℕ → Bool := fun r y : ℕ => P r (Tn 2 y) && !(P r (T y)); let C : ℕ → ℕ → ℕ → ℕ → ℕ := fun n h b r => ((I n).filter (fun x => x % (2 ^ h) = b ∧ Y r (Tn n x) = true)).card; let J : ℕ → ℕ := fun t => 9 ^ t; let h : ℕ → ℕ := fun t => J t - 3 ^ (t + 1); let V : ℕ → ℕ → Prop := fun t b => b < 2 ^ (h t) ∧ b % 2 = 1 ∧ K (h t) b = t; let R : ℕ → ℕ → ℕ := fun t b => C (J t) (h t) b (J t); let H : ℕ → ℕ := fun r => ((Finset.Icc 3 (6 ^ r)).filter (fun z => P r z = true)).sup (fun z => z); let D : ℕ → ℕ := fun r => Nat.log 3 (4 * H r); let F : ℕ → ℕ → ℕ := fun t b => (t + 2) * (3 ^ t) ^ (t + 1) * (1 + R t b); ∀ t s b c : ℕ, 2 ≤ t → 2 * t + 3 ≤ s → V t b → V s c → let d := D (J t); let E := Nat.log 3 (F s c); d ≤ E ∧ (12 * E ≤ 3 ^ t → (3 ^ t) ^ d ≤ F t b * (4 * d) ^ d))
~~~

</details>
