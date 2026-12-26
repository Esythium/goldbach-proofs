# 首入计数的平均判据、前缀比较与终点覆盖

[全辑索引](../README.md) · [首入计数的二进制前缀与稀疏对角判据](census.md)

本页列出数学题面和研究提示。折叠的 Lean 部分是需要证明的命题类型。条件定理只证明显式前提下的结论。

- [最小和最大前缀计数给出同一个峰高指数](#census-prefix-index)　等价定理
- [只控制前缀对数的累计平均也能判定 F₃](#census-mean-cutoff)　等价定理
- [超过倍长窗口时的非周期反例模型](#census-synthetic-window)　数学推导
- [后缀间距给出的生成函数和各次系数的周期](#census-mixed-periods)　数学推导
- [相同奇位数的前缀之间最短统一延迟](#census-prefix-delay)　等价定理
- [同一低层终点上方的计数向量只差循环平移](#census-lift-profile)　数学推导
- [两处奇位修正的四分之三指数覆盖界](#census-double-correction)　数学推导
- [两个奇位是否足以达到平方根覆盖指数](#census-double-radius)　开放问题 · 真值未定
- [同时规定二进制前缀和任意奇模起点类的 Newton 分配](#census-odd-filter)　数学推导
- [指定终点余字中奇输入时刻和的 Newton 公式](#census-marked-time)　数学推导
- [任意二进制前缀的逐终点二项式夹逼](#census-prefix-boxes)　数学推导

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

## 两次跨行比较

以下重复后面会用到的两条有限不等式及其推导，便于直接核对。等价命题不决定其中任一端的真值。记 binom 为二项式系数。

**保持终点的前缀转移**

给定 n,h≥0，0≤b<2^h，ℓ=K_h(b)，q=2·3^ℓ，N=n+h+q。对任意 w:ℕ→ℕ，I_n 中 K_n>ℓ 的起点的终点权重和至多是 I_N 中模 2^h 等于 b 的起点的终点权重和的 binom(n,ℓ+1) 倍。终点分别取 T^n 与 T^N。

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

**两行峰高界**

取 t≥2、s≥2t+3，分别选任意合格 b、c。令 d=D_{9^t}，F(v,c)=(v+2)(3^v)^{v+1}(1+R(v,c))，E=⌊log₃F(s,c)⌋。则 d≤E，且若 12E≤3^t，则 (3^t)^d≤F(t,b)(4d)^d。

对 v=t 或 s 及相应合格 a（即 b 或 c），令 n=3^v，r=9^v。按奇偶字双射，K_n≤v 的起点数至多 (v+1)n^v。census-prefix-transfer 对权重 1_{Y_r} 给出其余首入起点数至多 binom(n,v+1)R(v,a)，因为 n+h_v+2·3^v=r。相加得 A(3^v,9^v)≤F(v,a)。

若 d=0，两结论由 F≥1 即得。否则 scale-envelope 给出 d≤2·9^t，故 12d≤24·9^t≤3^s。scale-profile 与 Y 的单调性给出
$$
3^d\le (3^s/(4d))^d\le A(3^s,9^t)\le A(3^s,9^s)\le F(s,c).
$$
所以 d≤E。现在 12E≤3^t 时，较短一行也满足 12d≤3^t，直接用 scale-profile 得 (3^t)^d≤A(3^t,9^t)(4d)^d≤F(t,b)(4d)^d。

## 固定层的已知输入（census-prefix-newton）

给定前缀 $(h,b)$，$\ell=K_h(b)$，$B=T^h b$。第 $h+m$ 行中此前缀的起点唯一写成 $b+2^h v$，$v\in I_m$，前 h 步结束在 $z=B+3^\ell v$。因 $0\le B<3^\ell$，z 正好遍历 $[3^\ell2^m,3^\ell2^{m+1})$ 中模 $3^\ell$ 余 B 的数。因此 Carl 的 ReturnFilteredNewton 以 $c=3^\ell$ 已给出下述展开。若 $y$ 属于 $k=\ell+d$ 层，$d\ge1$，$q=q_k$，$0\le s<q$，则
$$
 C_y(s+tq;h,b)=\sum_{i=0}^d a_i\binom ti,\qquad a_i\in\mathbb N.
$$
也可以直接在余字中先留 s 个位置，再分 t 个整块。固定占用的 i 个整块，删去空块不改变同余，反向插回也一样，因而同样大小的整块子集有一样多的解。对 $i=d$，每个占用块只有一个奇位，余下最后一位在一个整周期内恰有一个解，得到 $a_d=q^{d-1}$。另一种验证是先选前 $d-1$ 个奇位，最后一位在余下连续尾段的选择数与尾段长度除以 q 至多相差 1，故
$$
 \left|C_y(m;h,b)-q^{-1}\binom md\right|\le\binom m{d-1}.
$$
比较最高次系数也能得出同一个 $a_d$。以下不将这个基本展开单独列为新问题。

## 低层边界与奇位都用完的情形

当 $d=0$ 且 $\ell\ge1$，余字只可能全偶。若第 $\ell$ 层的终点集合为 S，则在所有奇前缀 b 中，恰能成功的前缀数等于第 h 行中终点落在 $\{3^\ell+(2^my\bmod 3^\ell):y\in S\}$ 的奇起点数。由 $x=2^h+b$ 得 $T^h x\equiv B\bmod 3^\ell$，与全偶余字的终点同余式合用，再以带内代表唯一性判别即可。

## 多个修正位置与重数

给定 h,b、ℓ=K_h(b)，d≥1，k=ℓ+d，m≥d。设模 3^k 每个单位 z 至少有 μ 个表示 z≡Σ_{i=1}^d3^{d−i}2^{a_i}，0≤a₁<…<a_d<m。则对任意 n、w:ℕ→ℕ，μ 倍 I_n 中 K_n≥k 的终点权重和不超过 binom(n,k) 倍第 N=n+h+m 行中具有该前缀的终点权重和。d=2 且 m=2L，L 如 census-double-correction 时，μ 可取 ⌊L²/(4q_k)⌋。

按旧字最初 k 个奇位集合 S 分组，记 a=1+max S，v=T^a x。因 v 为单位，需修正的 z=2^{m+a}v−3^d T^h b 也是单位。任选其 μ 个表示，每个表示给出一个长 m+a 的余段，只有所选 d 个位置为奇。将其接在前缀后，再抄旧字余下的 n−a 位。与 census-prefix-transfer 相同，中间点模 3^k 同余，走完共同尾段后同层终点相等。固定 S 时，既能恢复 x 又能恢复所取表示，故计入 μ 重后仍单射。若 n<k 左边为空。

d=2 且 L<q_k 时，双奇位覆盖证明的误差小于主项的 9/16，故至少有 L²/(4q_k) 个解。L≥q_k 时，先任取前 L 个位置之一，再在后 L 位内至少有 ⌊L/q_k⌋ 个解，仍满足所需重数。

**单奇位修正（census-correction）。** 取 $d=1$，待解同余为 $2^a\equiv 2^my-3B\bmod 3^{\ell+1}$。右端为单位，每个长度 $q_{\ell+1}$ 的完整位置区间中恰有一个解。两奇位时还要同时处理两个短区间。

两奇位覆盖所用的完整特征和可与 [Pigno 和 Pinner 的二项特征和估计，式 (4.2)](https://www.numdam.org/item/10.5802/jtnb.927.pdf#page=10) 比较。下面单独推导所需特例，并处理各导子、两个位置区间和统一的覆盖误差。

## census-prefix-index

**最小和最大前缀计数给出同一个峰高指数**　等价定理　[L-collatz-census-prefix-index](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-census-prefix-index)

快捷映射 T 对偶数减半，对奇数 x 取 (3x+1)/2。Iₙ=[2ⁿ,2ⁿ⁺¹)，Kₙ(x) 数前 n 步的奇输入，零步取 0。对 t≥2 取 J=9ᵗ、h=J−3ᵗ⁺¹。合格 b 满足 0≤b&lt;2ʰ、b 为奇数、Kₕ(b)=t。记 R(t,b) 为 [2ᴶ,2ᴶ⁺¹) 中模 2ʰ 余 b 且第 J+2 步首次进入周期至多 J 的正圈的起点数。令 Lₜ(b)=ln(1+R(t,b))/(t²ln3)，Hⱼ 为 [3,6ʲ] 内周期至多 j 的点的最大值，空集取 0。任给实数 c≥0，证明下列两项分别等价于 limsup ln(1+Hⱼ)/ln j≤(1+c)/2。其一是合格 b 上 min Lₜ(b) 的上极限至多 c，其二是合格 b 上 max Lₜ(b) 的上极限至多 c。上极限随各自行指标趋于无穷取。

<details><summary>English statement and starting points</summary>

Let T halve even inputs and send odd x to (3x+1)/2. Put Iₙ=[2ⁿ,2ⁿ⁺¹) and let Kₙ(x) count the odd inputs in the first n steps from x, with K₀(x)=0. For t≥2 set J=9ᵗ and h=J−3ᵗ⁺¹. A residue 0≤b&lt;2ʰ is eligible if b is odd and Kₕ(b)=t. Let R(t,b) count starts in [2ᴶ,2ᴶ⁺¹) congruent to b modulo 2ʰ whose first entry into a positive cycle of period at most J occurs at step J+2. Put Lₜ(b)=ln(1+R(t,b))/(t²ln 3). Let Hⱼ be the largest periodic point of period at most j in [3,6ʲ], or zero for an empty set. Given any real c≥0, prove that limsup ln(1+Hⱼ)/ln j≤(1+c)/2 is equivalent both to limsup min Lₜ(b)≤c and to limsup max Lₜ(b)≤c. The extrema are over eligible residues at t and each upper limit is taken as the corresponding row index tends to infinity.

Use the peak lower bound for a full row and the weighted transfer to a prescribed prefix. Choose a minimizing residue in each row, bound the peak layer using index 2t+3 and then recover the coefficient at t itself. In reverse, a peak estimate limits the number of odd inputs still possible in the suffix, uniformly over residues. Include c=0 and empty peak sets. A large finite difference between the maximum and minimum does not refute equality of the upper limits.

</details>

**如何着手**　可从全行计数的峰高下界和指定前缀的加权转移开始。先给每行挑一个最小前缀，取较晚的第 2t+3 行控制第 t 行的峰高层数，再用本行得到系数。反方向从峰高推出余字还能容纳的奇输入数，对所有前缀同时计数。交付需覆盖 c=0 和空圈集。某行最大值与最小值相差很大，并不能否定两个上极限相同。

**纸面推导**

每个 t≥2 有 h_t≥t，前 t 位奇、其余全偶的奇偶字保证合格集合非空。由最大值界立即得到最小值界。从最小值界出发，对每一行 v 取最小者 c_v。于是 ln F(v,c_v)≤(1+c+o(1))v²ln3。在 census-two-rows 中取 s=2t+3，得到 d=O(t²)，再得 d(t ln3−O(ln t))≤ln F(t,c_t)，故 D_{9^t}≤(1+c+o(1))t。取 t=⌈log₉ j⌉，单调性给出所需峰高指数。

反过来，峰高界保证 D_{9^t}≤(1+c+o(1))t。进入平凡圈的终点不可能出现，而其余终点 y≤4H_{9^t}，所以余字最多有 (c+o(1))t 个奇位。若实际层数小于 t 就没有起点。令 a=max(0,D_{9^t}−t)，任意前缀的余字数至多 (a+1)(3^{t+1})^a。取对数再归一化得 limsup M_t≤c。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); let K : ℕ → ℕ → ℕ := fun n x => (W n x).card; let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => (Tn a y : ℕ) = y)).card); let Y : ℕ → ℕ → Bool := fun r y : ℕ => P r (Tn 2 y) && !(P r (T y)); let C : ℕ → ℕ → ℕ → ℕ → ℕ := fun n h b r => ((I n).filter (fun x => x % (2 ^ h) = b ∧ Y r (Tn n x) = true)).card; let J : ℕ → ℕ := fun t => 9 ^ t; let h : ℕ → ℕ := fun t => J t - 3 ^ (t + 1); let V : ℕ → ℕ → Prop := fun t b => b < 2 ^ (h t) ∧ b % 2 = 1 ∧ K (h t) b = t; let R : ℕ → ℕ → ℕ := fun t b => C (J t) (h t) b (J t); let H : ℕ → ℕ := fun r => ((Finset.Icc 3 (6 ^ r)).filter (fun z => P r z = true)).sup (fun z => z); let L : ℕ → ℕ → ℝ := fun t b => Real.log (1 + (R t b : ℝ)); ∀ c : ℝ, 0 ≤ c → (((∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ t : ℕ, N ≤ t → ∃ b : ℕ, V t b ∧ L t b ≤ ((c + ε) * (t : ℝ) ^ 2 * Real.log 3)) ↔ (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j : ℕ, N ≤ j → Real.log (1 + (H j : ℝ)) ≤ ((1 + c) / 2 + ε) * Real.log (j : ℝ))) ∧ ((∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ t : ℕ, N ≤ t → ∀ b : ℕ, V t b → L t b ≤ ((c + ε) * (t : ℝ) ^ 2 * Real.log 3)) ↔ (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j : ℕ, N ≤ j → Real.log (1 + (H j : ℝ)) ≤ ((1 + c) / 2 + ε) * Real.log (j : ℝ)))))
~~~

</details>

## census-mean-cutoff

**只控制前缀对数的累计平均也能判定 F₃**　等价定理　[L-collatz-census-mean-cutoff](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-census-mean-cutoff)

快捷映射 T 对偶数减半，对奇数 x 取 (3x+1)/2。Iₙ=[2ⁿ,2ⁿ⁺¹)，Kₙ(x) 数前 n 步的奇输入，零步取 0。对 t≥2 取 J=9ᵗ、h=J−3ᵗ⁺¹。合格 b 满足 0≤b&lt;2ʰ、b 为奇数、Kₕ(b)=t。记 R(t,b) 为 [2ᴶ,2ᴶ⁺¹) 中模 2ʰ 余 b 且第 J+2 步首次进入周期至多 J 的正圈的起点数。令 mₜ 为 ln(1+R(t,b))/(t² ln 3) 在合格 b 上的最小值。设 a=40/19，c=a/exp(1−1/a)−1。证明所有正周期点有统一上界当且仅当对每个实数 ε&gt;0，所有充分大的整数 X 都满足从 t=2 到 X 的 mₜ 之和至多为 (c+ε)X。

<details><summary>English statement and starting points</summary>

Let T halve even inputs and send odd x to (3x+1)/2. Put Iₙ=[2ⁿ,2ⁿ⁺¹) and let Kₙ(x) count the odd inputs in the first n steps from x, with K₀(x)=0. For t≥2 set J=9ᵗ and h=J−3ᵗ⁺¹. A residue 0≤b&lt;2ʰ is eligible if b is odd and Kₕ(b)=t. Let R(t,b) count starts in [2ᴶ,2ᴶ⁺¹) congruent to b modulo 2ʰ whose first entry into a positive cycle of period at most J occurs at step J+2. Let mₜ be the minimum of ln(1+R(t,b))/(t² ln 3) over eligible residues. Set a=40/19 and c=a/exp(1−1/a)−1. Prove that all positive periodic points are uniformly bounded if and only if, for every real ε&gt;0 and every sufficiently large integer X, the sum of mₜ from t=2 through X is at most (c+ε)X.

The two-row comparison converts one prefix estimate into a peak constraint. A cumulative bound first yields only mₜ=O(t). Use that coarse estimate to exclude oversized layers. Then measure the minimum accumulated loss across the rows following one high peak. Try an end index near exp(1−1/a) times the starting index. Prove both directions. An isolated large row does not refute the mean condition, and the equivalence leaves the required average bound open.

</details>

**如何着手**　两行比较能把单个前缀的上界变成周期峰高的限制。累计条件只直接给出 mₜ 至多线性增长。先用这条粗界排除过高的层，再考察若某行峰高超标，它在随后一段行上必然造成多大的累计损失。可尝试取段尾为段首乘 exp(1−1/a)。须证明两个方向。孤立的高行本身不能反驳平均条件，等价性也没有提供所需平均上界。

**纸面推导**

记 λ=exp(1−1/a)，c*=a/λ−1。因 a>1 有 ln a>1−1/a，故 c*>0。合格集合非空，取最小值同 census-prefix-index。F₃ 时 m_t 最终为零。反向若累计平均满足条件，因各项非负，有 m_s=O(s)。以最小者 b_s 代入 census-two-rows 的第一界，取 s=2t+3，得 D_{9^t}=O(t³)。所以对所有充分大的 t 可用第二界。写 d_t=D_{9^t}，则
$$
m_t\ge (d_t/t)(1-O(\ln t/t))-1-O(1/t).
$$
若 F₃ 失败，scale-index 与 scale-cutoff 给出某固定 η>0 和任意大的 j 使 ln(1+H_j)>(20/19+η)ln j。于是取 u=⌈log₉ j⌉，得 d_u≥(a+η)u 对这些充分大的 u 成立。对 u≤t≤λu，因 d_t≥d_u，故 m_t≥(a+η)u/t−1−o(1)，误差在该段上一致。取 X=⌊λu⌋，只保留此段求和，所得上极限至少为
$$
 ((a+\eta)\ln\lambda-\lambda+1)/\lambda
 =c_*+\eta\ln\lambda/\lambda>c_* .
$$
矛盾。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); let K : ℕ → ℕ → ℕ := fun n x => (W n x).card; let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => (Tn a y : ℕ) = y)).card); let Y : ℕ → ℕ → Bool := fun r y : ℕ => P r (Tn 2 y) && !(P r (T y)); let C : ℕ → ℕ → ℕ → ℕ → ℕ := fun n h b r => ((I n).filter (fun x => x % (2 ^ h) = b ∧ Y r (Tn n x) = true)).card; let J : ℕ → ℕ := fun t => 9 ^ t; let h : ℕ → ℕ := fun t => J t - 3 ^ (t + 1); let V : ℕ → ℕ → Prop := fun t b => b < 2 ^ (h t) ∧ b % 2 = 1 ∧ K (h t) b = t; let R : ℕ → ℕ → ℕ := fun t b => C (J t) (h t) b (J t); let m : ℕ → ℝ := fun t => Real.log (1 + ((sInf {n : ℕ | ∃ b : ℕ, V t b ∧ R t b = n} : ℕ) : ℝ)) / ((t : ℝ) ^ 2 * Real.log 3); let a : ℝ := 40 / 19; let c : ℝ := a / Real.exp (1 - 1 / a) - 1; ((∃ B : ℕ, ∀ x p : ℕ, 1 ≤ x → 0 < p → Tn p x = x → x ≤ B) ↔ (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X → (∑ t ∈ Finset.Icc 2 X, m t) ≤ (c + ε) * (X : ℝ))))
~~~

</details>

## census-synthetic-window

**超过倍长窗口时的非周期反例模型**　数学推导　[L-collatz-census-synthetic-window](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-census-synthetic-window)

快捷映射 T 对偶数减半，对奇数 x 取 (3x+1)/2。Iₙ=[2ⁿ,2ⁿ⁺¹)，Kₙ(x) 数前 n 步的奇输入，零步取 0。第 k 层由 3ᵏ&lt;y&lt;2·3ᵏ 且 3∤y 的整数构成。取随 r 嵌套不减、只含各层整数的有限集 Sᵣ，最大层数 dᵣ 为空时取 0。对 t≥2 写 J=9ᵗ、h=J−3ᵗ⁺¹，合格 b 是满足 Kₕ(b)=t 的奇数 0≤b&lt;2ʰ。B(t,b) 数第 J 行中模 2ʰ 余 b 且第 J 步落入 S(J) 的起点。证明任给实数 w&gt;2 都可选择上述集合，使 dᵣ≤2r 且 limsup dᵣ/log₃r&gt;20/19，同时每个充分大的整数 u 都允许某个整数 t∈[u,wu] 使所有合格 b 满足 ln(1+B(t,b))≤t²ln3/19。

<details><summary>English statement and starting points</summary>

Let T halve even inputs and send odd x to (3x+1)/2. Put Iₙ=[2ⁿ,2ⁿ⁺¹) and let Kₙ(x) count the odd inputs in the first n steps from x, with K₀(x)=0. Layer k consists of integers 3ᵏ&lt;y&lt;2·3ᵏ with 3 not dividing y. Consider increasing by inclusion finite sets Sᵣ of such integers, with largest layer dᵣ taken to be zero for the empty set. For t≥2 put J=9ᵗ, h=J−3ᵗ⁺¹. A residue 0≤b&lt;2ʰ is eligible if odd with Kₕ(b)=t. Let B(t,b) count starts in row J congruent to b modulo 2ʰ and reaching the set S at index J after J steps. For every real w&gt;2 construct the sets so that dᵣ≤2r and limsup dᵣ/log₃ r&gt;20/19, yet every sufficiently large integer u admits an integer t in [u,wu] such that all eligible b satisfy ln(1+B(t,b))≤t²ln 3/19.

For genuine periodic targets one successful sample from each [u,2u] suffices for boundedness. Here keep actual orbits and nesting but relax periodicity. Try adding a new high endpoint at increasingly separated indices, keeping all previous endpoints. Handle intervals lying before the next jump as well as those crossing it, with one row serving all eligible residues. Success only shows that wider intervals would require further arithmetic restrictions on the targets. It constructs no periodic orbit.

</details>

**如何着手**　对真实周期终点，每段 [u,2u] 的一次成功选择足以推出周期点有界。这里去掉周期性，保留真实迭代和集合单调性。可在越来越远的行上加入新的高层终点，随后永久保留。须分别处理选到下一次跳跃之前和跨过跳跃的窗口，且同一行要适合所有合格前缀。构造若成立，只能说明加宽区间时还需使用终点之间的算术联系，不能推出真实圈存在。

**纸面推导**

令 λ=w。取 40/19<β<min(20λ/19,4)。选充分大的整数 u₁，再取 u_{i+1}=u_i²。自 r=9^{u_i} 起永久加入 y_i=3^{k_i}+1，k_i=⌊βu_i⌋。空集层数记零。显然 d_r≤2r 且沿这些跳点 d_r/log₃r→β/2>20/19。给定 u_i≤u<u_{i+1}，若 ⌊λu⌋<u_{i+1}，取 t=⌊λu⌋，则 d_{9^t}/t≤β/λ+o(1)<20/19。否则取 t=u，由 u≥u_{i+1}/λ 同样有 d_{9^t}/t=o(1)。两种情况下存在固定 0≤γ<1/19，使余字最多有 γt 个奇位。用 (1+⌊γt⌋)·(3^{t+1})^{⌊γt⌋} 对所有余字计数，即得严格余量。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); let K : ℕ → ℕ → ℕ := fun n x => (W n x).card; let J : ℕ → ℕ := fun t => 9 ^ t; let h : ℕ → ℕ := fun t => J t - 3 ^ (t + 1); let V : ℕ → ℕ → Prop := fun t b => b < 2 ^ (h t) ∧ b % 2 = 1 ∧ K (h t) b = t; let B : (ℕ → Finset ℕ) → ℕ → ℕ → ℕ := fun S t b => ((I (J t)).filter (fun x => x % (2 ^ (h t)) = b ∧ Tn (J t) x ∈ S (J t))).card; let d : (ℕ → Finset ℕ) → ℕ → ℕ := fun S r => (S r).sup (fun y => Nat.log 3 y); let U : ℕ → ℕ → Prop := fun k y => 3 ^ k < y ∧ y < 2 * 3 ^ k ∧ y % 3 ≠ 0; ∀ w : ℝ, 2 < w → ∃ S : ℕ → Finset ℕ, Monotone S ∧ (∀ r : ℕ, d S r ≤ 2 * r ∧ ∀ y ∈ S r, U (Nat.log 3 y) y) ∧ (∃ a : ℝ, 20 / 19 < a ∧ ∀ N : ℕ, ∃ r : ℕ, N ≤ r ∧ a * Real.log (r : ℝ) ≤ (d S r : ℝ) * Real.log 3) ∧ (∃ N : ℕ, ∀ u : ℕ, N ≤ u → ∃ t : ℕ, u ≤ t ∧ (t : ℝ) ≤ w * (u : ℝ) ∧ ∀ b : ℕ, V t b → Real.log (1 + (B S t b : ℝ)) ≤ (t : ℝ) ^ 2 * Real.log 3 / 19))
~~~

</details>

## census-mixed-periods

**后缀间距给出的生成函数和各次系数的周期**　数学推导　[L-collatz-census-mixed-periods](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-census-mixed-periods)

快捷映射 T 对偶数减半，对奇数 x 取 (3x+1)/2。Iₙ=[2ⁿ,2ⁿ⁺¹)，Kₙ(x) 数前 n 步的奇输入，零步取 0。前缀 (h,b) 指 h≥0、0≤b&lt;2ʰ。置 ℓ=Kₕ(b)，Cᵦ(m,y) 数第 h+m 行模 2ʰ 余 b、在 h+m 步后到达 y 的起点。取整数 k&gt;ℓ、d=k−ℓ，固定 3ᵏ&lt;y&lt;2·3ᵏ 且 3∤y。置 q₀=1，j&gt;0 时 qⱼ=2·3^(j−1)。证明将 Σ\_{m≥0} Cᵦ(m,y)zᵐ 乘以从 j=ℓ 到 k 的全部因子 1−z^(qⱼ)，得到非负整系数多项式，次数小于这些 qⱼ 之和，且在 1 处取值为从 ℓ 到 k−1 的 qⱼ 之积。另证从 m=0 起，Cᵦ(m,y) 可表示为 Σ\_{i=0}^d aᵢ(m)mⁱ，其中 aᵢ 是以 q\_(k−i) 为周期的复值函数。

<details><summary>English statement and starting points</summary>

Let T halve even inputs and send odd x to (3x+1)/2. Put Iₙ=[2ⁿ,2ⁿ⁺¹) and let Kₙ(x) count the odd inputs in the first n steps from x, with K₀(x)=0. A prefix (h,b) has h≥0 and 0≤b&lt;2ʰ. Write ℓ=Kₕ(b) and let Cᵦ(m,y) count starts in row h+m congruent to b modulo 2ʰ and reaching y after h+m steps. Take an integer k&gt;ℓ, put d=k−ℓ and fix 3ᵏ&lt;y&lt;2·3ᵏ with 3 not dividing y. Put q₀=1 and qⱼ=2·3^(j−1) for j&gt;0. Show that multiplying the series Σ\_{m≥0} Cᵦ(m,y)zᵐ by the factors 1−z^(qⱼ) for ℓ≤j≤k gives a polynomial with nonnegative integer coefficients, degree below the sum of these qⱼ and value at 1 equal to the product of qⱼ for ℓ≤j&lt;k. Also show that for all m≥0, Cᵦ(m,y)=Σ\_{i=0}^d aᵢ(m)mⁱ for complex-valued functions aᵢ having period q\_(k−i).

A nonnegative Newton expansion along one full period is known. Record positive gaps backwards from the last odd position and put the initial even steps in a separate segment. Reduce the gaps by their individual periods and inspect the multiplicities at roots of unity. Recover the numerator mass, support and periods of each degree, including m=0. A shorter actual period does not contradict the asserted periods.

</details>

**如何着手**　已知沿单一整周期的非负 Newton 展开。可从最后一个奇位往前写正间距，把首个奇位以前的偶步另作一段。不同间距分别按更小的周期折回，再看单位根处哪些极点足够重，能贡献 m 的高次幂。交付应给出多项式的精确总质量、支撑和各次周期，含 m=0。出现更短周期不构成反例。

**纸面推导**

以 P 表示题中乘积所得的幂级数，d+1 个分母因子相乘后的各项按因子下标的子集展开。后缀中奇位前空档为 a≥0，从最末奇位往回依次取正间距 g₁,…,g_d。最末位到末端的长度为 g₁，故 m=a+Σg_i。记 B=T^h b。以模 3^k 的单位逆元表示负幂，将同余式除以 2^m 后得
$$
 y\equiv 3^dB2^{-m}+\sum_{i=1}^d 3^{i-1}2^{-(g_1+\cdots+g_i)}.
$$
每个 g_i 可按 q_{k−i+1} 折回到 1 至该周期，a 按 q_ℓ 折回到 0 至 q_ℓ−1。全部周期倍数可独立添加，所得几何级数即分母。P 按合格代表元的总长度计数，其次数至多为周期和减一。固定其余代表元，右边是 2^{−g₁} 乘一个模 3 为 1 的单位，因此 g₁ 恰有一个选择，给出 P(1)。

在复数上作部分分式。根 ζ 处重数为 r 的极点只贡献 ζ^{−m} 乘次数至多 r−1 的多项式。要贡献 m^i 至少须 i+1 个分母因子在此消失。因各 q_j 逐级整除，必有 ζ^{q_{k−i}}=1。分式为真分式，故结论从 m=0 起就成立。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); let K : ℕ → ℕ → ℕ := fun n x => (W n x).card; let C : ℕ → ℕ → ℕ → ℕ → ℕ := fun h b m y => ((I (h + m)).filter (fun x => x % (2 ^ h) = b ∧ Tn (h + m) x = y)).card; let U : ℕ → ℕ → Prop := fun k y => 3 ^ k < y ∧ y < 2 * 3 ^ k ∧ y % 3 ≠ 0; let q : ℕ → ℕ := fun j => if j = 0 then 1 else 2 * 3 ^ (j - 1); ∀ h b k y : ℕ, b < 2 ^ h → K h b < k → U k y → (let l := K h b; let d := k - l; let V := Finset.Icc l k; let N := ∑ j ∈ V, q j; let P : ℕ → ℤ := fun n => ∑ A ∈ V.powerset, (let w := ∑ j ∈ A, q j; if w ≤ n then (-1 : ℤ) ^ A.card * (C h b (n - w) y : ℤ) else 0); (∀ n : ℕ, 0 ≤ P n ∧ (N ≤ n → P n = 0)) ∧ (∑ n ∈ Finset.range N, P n) = ((∏ j ∈ Finset.Ico l k, q j : ℕ) : ℤ) ∧ (∃ a : ℕ → ℕ → ℂ, (∀ i m : ℕ, i ≤ d → a i (m + q (k - i)) = a i m) ∧ (∀ m : ℕ, (C h b m y : ℂ) = ∑ i ∈ Finset.range (d + 1), a i m * (m : ℂ) ^ i))))
~~~

</details>

## census-prefix-delay

**相同奇位数的前缀之间最短统一延迟**　等价定理　[L-collatz-census-prefix-delay](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-census-prefix-delay)

快捷映射 T 对偶数减半，对奇数 x 取 (3x+1)/2。Iₙ=[2ⁿ,2ⁿ⁺¹)，Kₙ(x) 数前 n 步的奇输入，零步取 0。前缀 (h,b) 指 h≥0、0≤b&lt;2ʰ。置 ℓ=Kₕ(b)，Cᵦ(m,y) 数第 h+m 行模 2ʰ 余 b、在 h+m 步后到达 y 的起点。另取前缀 (j,c)，要求 Kⱼ(c)=ℓ，并同样定义 C𝑐。令 q=2·3^ℓ。给定 D≥0，证明下面两项等价。对每个 m≥0、k&gt;ℓ 和 3ᵏ&lt;y&lt;2·3ᵏ、3∤y，有 Cᵦ(m,y)≤C𝑐(m+D,y)。对每个整数 0≤r&lt;q，存在整数 0≤a&lt;q 且 a≤r+D，使 2ᵃ+3Tʲc 与 2ᴰ(2ʳ+3Tʰb) 模 3^(ℓ+1) 同余。

<details><summary>English statement and starting points</summary>

Let T halve even inputs and send odd x to (3x+1)/2. Put Iₙ=[2ⁿ,2ⁿ⁺¹) and let Kₙ(x) count the odd inputs in the first n steps from x, with K₀(x)=0. A prefix (h,b) has h≥0 and 0≤b&lt;2ʰ. Write ℓ=Kₕ(b) and let Cᵦ(m,y) count starts in row h+m congruent to b modulo 2ʰ and reaching y after h+m steps. Take another prefix (j,c) with Kⱼ(c)=ℓ and define C𝑐 similarly. Put q=2·3^ℓ. For D≥0 prove that the following are equivalent. For every integer m≥0, k&gt;ℓ and 3ᵏ&lt;y&lt;2·3ᵏ with 3 not dividing y, Cᵦ(m,y)≤C𝑐(m+D,y). For each integer 0≤r&lt;q, some integer 0≤a&lt;q satisfies a≤r+D and 2ᵃ+3Tʲc is congruent to 2ᴰ(2ʳ+3Tʰb) modulo 3^(ℓ+1).

Powers of two traverse all units for this modulus. Find the permutation from r to a and try changing just the earliest odd position within its block, shifting every later one by D. Check strict order and injectivity. Conversely, if one r fails the test, seek an endpoint in a row with one remaining odd position. This turns a uniform delay into a finite test. Equal odd counts alone do not justify zero delay.

</details>

**如何着手**　已知 2 的幂在所用模数下遍历所有单位。先找出 r 到 a 的置换，尝试在原余字中只重排最早的奇位，其余奇位都后移 D。要检查严格先后次序和映射单射性。反方向若某个 r 没有解，可在仅有一个余奇位的行构造失败终点。这样能用有限检验确定统一延迟，不能从相同奇位数直接推断零延迟。

**纸面推导**

写 B=T^h b、B′=T^j c。令 f(r) 为 0≤a<q 内解 2^a+3B′≡2^D(2^r+3B) (mod 3^{ℓ+1}) 的唯一 a，先不加 a≤r+D 的限制。模 3^{ℓ+1} 的单位先乘 2^D 再加 3 的倍数得到置换，故 f 是置换。设旧余字有 d≥1 个奇位，最早者 a=qv+r。取新余字，最早者改为 a′=qv+f(r)，其余各位均加 D。条件保证 a′≤a+D，严格的先后次序保持。首项 3^d B 和第一个奇位项 3^{d−1}2^a 合起来在新式中恰好同余于旧式乘 2^D，模数为 3^{ℓ+d}。其余项显然也成立。故命中同一 y，且可由 f 的逆恢复全字。

若有 r 使 f(r)>r+D，取 m=r+1，唯一奇位在 r，令 y 为对应真实终点。新前缀若能在 m+D 位后到达 y，就恰有一个奇位，其位置模 q 等于 f(r)，但允许的最大位置只有 r+D。矛盾。最后 D=q−1 总满足条件。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); let K : ℕ → ℕ → ℕ := fun n x => (W n x).card; let C : ℕ → ℕ → ℕ → ℕ → ℕ := fun h b m y => ((I (h + m)).filter (fun x => x % (2 ^ h) = b ∧ Tn (h + m) x = y)).card; let U : ℕ → ℕ → Prop := fun k y => 3 ^ k < y ∧ y < 2 * 3 ^ k ∧ y % 3 ≠ 0; ∀ h b j c D : ℕ, b < 2 ^ h → c < 2 ^ j → K h b = K j c → (let l := K h b; let q := 2 * 3 ^ l; ((∀ m k y : ℕ, l < k → U k y → C h b m y ≤ C j c (m + D) y) ↔ (∀ r : ℕ, r < q → ∃ a : ℕ, a < q ∧ a ≤ r + D ∧ Nat.ModEq (3 ^ (l + 1)) (2 ^ a + 3 * Tn j c) (2 ^ D * (2 ^ r + 3 * Tn h b))))))
~~~

</details>

## census-lift-profile

**同一低层终点上方的计数向量只差循环平移**　数学推导　[L-collatz-census-lift-profile](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-census-lift-profile)

快捷映射 T 对偶数减半，对奇数 x 取 (3x+1)/2。Iₙ=[2ⁿ,2ⁿ⁺¹)，Kₙ(x) 数前 n 步的奇输入，零步取 0。前缀 (h,b) 指 h≥0、0≤b&lt;2ʰ。置 ℓ=Kₕ(b)，Cᵦ(m,y) 数第 h+m 行模 2ʰ 余 b、在 h+m 步后到达 y 的起点。另取前缀 (j,c) 使 Kⱼ(c)=ℓ。令 m≥0、d≥1、0&lt;u&lt;3ᵈ、3∤u，置 yᵢ=3^(ℓ+d)+u+3ᵈi，0≤i&lt;3^ℓ。若 2ᵐδ+Tʰb≡Tʲc (mod 3^ℓ)，证明 Cᵦ(m,yᵢ)=C𝑐(m,y\_(i+δ))，下标按 3^ℓ 循环。对 i 求和等于第 m 行终点为 3ᵈ+u 的起点数。再证对每个 ℓ≥2 和 m≥0，所有充分大的 h 下，每个 δ≥0 均可由某对 j=h 的奇前缀实现。

<details><summary>English statement and starting points</summary>

Let T halve even inputs and send odd x to (3x+1)/2. Put Iₙ=[2ⁿ,2ⁿ⁺¹) and let Kₙ(x) count the odd inputs in the first n steps from x, with K₀(x)=0. A prefix (h,b) has h≥0 and 0≤b&lt;2ʰ. Write ℓ=Kₕ(b) and let Cᵦ(m,y) count starts in row h+m congruent to b modulo 2ʰ and reaching y after h+m steps. Take a second prefix (j,c) with Kⱼ(c)=ℓ. Let m≥0, d≥1 and 0&lt;u&lt;3ᵈ with 3 not dividing u. Put yᵢ=3^(ℓ+d)+u+3ᵈi for 0≤i&lt;3^ℓ. If 2ᵐδ+Tʰb≡Tʲc modulo 3^ℓ, prove Cᵦ(m,yᵢ)=C𝑐(m,y\_(i+δ)), with indices modulo 3^ℓ. The sum over i equals the number of starts in row m ending at 3ᵈ+u. Also prove that for each ℓ≥2 and m≥0, every sufficiently large h allows every δ≥0 to be realized by some pair of odd prefixes of common length h.

Compare the single term changed by a prefix substitution at fixed suffix, then reduce modulo 3ᵈ to check the sum. To realize all shifts with odd starts, reserve the final odd position in a complete exponent period. Include every shift at the same length. If one prefix is fixed, the other endpoint could be forced to be divisible by 3. Such a failure does not refute the assertion about choosing a pair.

</details>

**如何着手**　给定余字时先比较两种前缀在末点同余中的唯一不同项，再将模数降到 3ᵈ 核对总和。实现任意平移还需构造奇起点，可以把最后一个奇位留在完整的指数周期中调整。交付要包括同一长度上全部平移。若只固定某一个起始前缀，另一前缀的结束值可能被迫被 3 整除，这种失败不能反驳成对选择。

**纸面推导**

下文的末点改变量在模 $3^{\ell+d}$ 的剩余类中计算。事实上，对同一个余字，设改变前缀前后的末点为 $y,y'$，则
$$
2^m(y'-y)\equiv 3^d(T^jc-T^hb)\pmod{3^{\ell+d}}.
$$
故 $y'\equiv y+3^d\delta\pmod{3^{\ell+d}}$。取回开带内的唯一代表时，相应下标是 $(i+\delta)\bmod 3^\ell$，即使越过末项也成立。

记 B=T^h b、B′=T^j c、k=ℓ+d。对每个 d 奇位余字，同余式将终点确定到模 3^k 的唯一单位类。更换前缀只改动首项 3^d B，终点改变量正好为 3^dδ。降到模 3^d，首项消失，得到无前缀的余字终点同余。给定 u 后所有合格余字各进一个上层代表，求和即得第二式。

对每个 δ，可择两个模 3^ℓ 的单位类，差为 2^mδ，先避开模 3 至多两个禁类。若 ℓ≥2，规定前 ℓ−1 位全奇，其后留 q_ℓ 位以上，先令前 ℓ−1 步结束值的代表为 V。在余下 m′≥q_ℓ 位中仅用一个奇位 a，解 2^a≡2^{m′}z−3V (mod 3^ℓ)，右侧为单位，故在首个完整周期内总能取到 a。这就能在同一固定的足够长的行实现任一指定单位类 z，且起点为奇。减去行的左端点得到前缀 b，由平移公式，前缀结束值的剩余类不变。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); let K : ℕ → ℕ → ℕ := fun n x => (W n x).card; let C : ℕ → ℕ → ℕ → ℕ → ℕ := fun h b m y => ((I (h + m)).filter (fun x => x % (2 ^ h) = b ∧ Tn (h + m) x = y)).card; ((∀ h b j c d m u : ℕ, b < 2 ^ h → c < 2 ^ j → K h b = K j c → 0 < d → u < 3 ^ d → u % 3 ≠ 0 → (let l := K h b; let n := 3 ^ l; let Y : ℕ → ℕ := fun i => 3 ^ (l + d) + u + 3 ^ d * i; (∀ δ : ℕ, Nat.ModEq n (2 ^ m * δ + Tn h b) (Tn j c) → ∀ i : ℕ, i < n → C h b m (Y i) = C j c m (Y ((i + δ) % n))) ∧ (∑ i ∈ Finset.range n, C h b m (Y i)) = C 0 0 m (3 ^ d + u))) ∧ (∀ l m : ℕ, 2 ≤ l → ∃ N : ℕ, ∀ h : ℕ, N ≤ h → ∀ δ : ℕ, ∃ b c : ℕ, b < 2 ^ h ∧ c < 2 ^ h ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ K h b = l ∧ K h c = l ∧ Nat.ModEq (3 ^ l) (2 ^ m * δ + Tn h b) (Tn h c))))
~~~

</details>

## census-double-correction

**两处奇位修正的四分之三指数覆盖界**　数学推导　[L-collatz-census-double-correction](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-census-double-correction)

快捷映射 T 对偶数减半，对奇数 x 取 (3x+1)/2。Iₙ=[2ⁿ,2ⁿ⁺¹)，Kₙ(x) 数前 n 步的奇输入，零步取 0。对任意整数 k≥2，取 q=2·3^(k−1)，L=⌈4(2+ln q)q^(3/4)⌉。证明对每个不被 3 整除的自然数 z，都有整数 0≤a&lt;L≤b&lt;2L 使 3·2ᵃ+2ᵇ≡z (mod 3ᵏ)。并证明任取 h≥0、0≤c&lt;2ʰ 且 Kₕ(c)=k−2，对每个 m≥2L 和每个 3ᵏ&lt;y&lt;2·3ᵏ、3∤y，都存在第 h+m 行模 2ʰ 余 c 的起点，在第 h+m 步到达 y。

<details><summary>English statement and starting points</summary>

Let T halve even inputs and send odd x to (3x+1)/2. Put Iₙ=[2ⁿ,2ⁿ⁺¹) and let Kₙ(x) count the odd inputs in the first n steps from x, with K₀(x)=0. For any integer k≥2 set q=2·3^(k−1) and L=⌈4(2+ln q)q^(3/4)⌉. Prove that every natural z not divisible by 3 admits integers 0≤a&lt;L≤b&lt;2L such that 3·2ᵃ+2ᵇ≡z modulo 3ᵏ. Also prove that, given h≥0 and 0≤c&lt;2ʰ with Kₕ(c)=k−2, for every m≥2L and 3ᵏ&lt;y&lt;2·3ᵏ with 3 not dividing y, some start in row h+m is congruent to c modulo 2ʰ and reaches y after h+m steps.

One adjustable odd position can use a full period. For two positions expand the two interval indicators in characters of the unit group and study the sum of χ(u)ψ(z−3u). Group by the smallest modulus of ψ and look for cancellation across triples of lifts after squaring. Include imprimitive characters, small moduli and passage from congruence to an actual endpoint. A missing residue must be a unit tested against the stated ordered intervals. Coverage of most units would not correct every prefix.

</details>

**如何着手**　一个奇位通常用完整周期做修正。可先把两段指数区间的指示函数按单位群字符展开，处理和式 Σχ(u)ψ(z−3u)。按 ψ 所需的最小模数分组，必要时对平方求和后利用三重提升的消去。交付包括所有非本原字符、短模数和从同余还原真实终点。若找到遗漏单位，需要同时满足两段位置条件。只证明大部分单位有表示，尚不能对任一前缀作统一校正。

**纸面推导**

**矩形计数的统一误差。** 后面按前缀夹逼计数还需要使用本证明中的定量估计。令 $I,J$ 是两个非负整数区间，各含至多 $q$ 个整数，允许长度不同和相互重叠。记 $N_z(I,J)$ 为 $I\times J$ 中满足 $3\cdot2^a+2^b\equiv z\pmod{3^k}$ 的有序对数，此处不加 $a<b$。对任意单位 $z$，有
$$
\left|N_z(I,J)-\frac{|I|\,|J|}{q}\right|\le9(2+\ln q)^2\sqrt q .
$$
为看清下文的字符计算如何给出这一步，对每个区间用归一化系数 $A_r=q^{-1}\sum_{a\in I}\exp(-2\pi i ra/q)$，$B_s$ 同理。每个区间内无两个指数模 $q$ 相同，故展开准确计数，常数项贡献 $|I||J|/q$。第 $j$ 组只需将三项上界相乘，即所有可经该层分解的第一组系数绝对值之和、最小层为 $j$ 的非平凡第二组系数绝对值之和，以及对应字符和的上界。按下文估计，其积至多
$$
(2+\ln q_j)\frac{q_j}{q}(1+\ln q_j)\frac{3q}{\sqrt{q_j}}
\le3(2+\ln q)^2\sqrt{q_j}.
$$
因 $\sum_{j=1}^k\sqrt{q_j}\le \sqrt q/(1-1/\sqrt 3)<3\sqrt q$，即得所列误差。这里的误差估计只用 $|I|,|J|\le q$，与下文选用的 $L$ 无关。应用到相邻的两个长 $L$ 区间时，只有 $L<q$ 才需这条估计。

L≥q 时取 a=0，按单位循环选 b 即得。以下设 L<q。令 U_j 是模 3^j 的单位群，q_j=|U_j|，令 χ_r(2^v)=exp(2πirv/q) 为 U_k 上的字符。把两个位置区间在 U_k 中的指示函数按这些字符展开，系数分别记 A_r、B_s，常数项均为 L/q。非零频率的系数绝对值至多 1/(2min(r,q−r))，由等比求和与正弦弦线下界即得。能经 U_j 分解的非零频率是 q/q_j 的倍数，它们的绝对系数总和至多 (1+ln q_j)q_j/q。包含常数项则至多 2+ln q_j。

解数等于 Σ_{r,s}A_r B_s J_{r,s}，其中
$$
 J_{r,s}=\sum_{u\in U_k}\chi_r(u)\chi_s(z-3u).
$$
s=0 时仅 r=0 贡献 L²/q。其余按 χ_s 能经 U_j 分解的最小 j≥1 分组。若 χ_r 不经 U_j 分解，按同一模 3^j 的提升求和即消去。否则和为 U_j 上相应和的 q/q_j 倍。下证其绝对值至多 3q/√q_j。

j=1 时用平凡界。j≥2 时先在 U_j 上令 u=zv，可忽略单位模长常数。将平方展开，把两变量写成 wv,v，得到
$$
 |J^{(j)}_{r,s}|^2=\sum_{w\in U_j}\chi_r(w)
 \sum_{v\in U_j}\chi_s(1+3(1-w)v/(1-3v)).
$$
v↦v/(1−3v) 是单位置换，逆为 x↦x/(1+3x)。若 3(1−w) 的三进赋值介于 1 和 j−2，内和所取的值按模 3^{j−1} 的三重提升等重出现。χ_s 在每组三重提升上求和为零，因为它在核 {1+c3^{j−1}:0≤c<3} 上非平凡。故只余 w≡1 (mod 3^{j−2})，至多 9 个，各项绝对值至多 q_j。即得所需界。

全部非常数项模长之和至多
$$
 3(2+\ln q)^2\sum_{j=1}^k\sqrt{q_j}
 <9(2+\ln q)^2\sqrt q<L^2/q.
$$
因此解数为正。对指定前缀令 z=2^m y−9T^h b_0，m≥2L，b_0 为前缀代表。这是单位，将上式代入余字终点同余即可。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); let K : ℕ → ℕ → ℕ := fun n x => (W n x).card; let q : ℕ → ℕ := fun j => if j = 0 then 1 else 2 * 3 ^ (j - 1); let U : ℕ → ℕ := fun q => ⌈4 * (2 + Real.log (q : ℝ)) * Real.rpow (q : ℝ) ((3 : ℝ) / 4)⌉₊; ∀ k : ℕ, 2 ≤ k → (let L := U (q k); (∀ z : ℕ, z % 3 ≠ 0 → ∃ a b : ℕ, a < L ∧ L ≤ b ∧ b < 2 * L ∧ Nat.ModEq (3 ^ k) (3 * 2 ^ a + 2 ^ b) z) ∧ (∀ h c m y : ℕ, c < 2 ^ h → K h c + 2 = k → 2 * L ≤ m → 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 → ∃ x ∈ I (h + m), x % (2 ^ h) = c ∧ Tn (h + m) x = y)))
~~~

</details>

## census-double-radius

**两个奇位是否足以达到平方根覆盖指数**　开放问题 · 真值未定　[L-collatz-census-double-radius](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-census-double-radius)

开放问题，真值未知。给定整数 k≥2，以 Mₖ 记最小整数 m，使任意不被 3 整除的自然数 z 都有整数 0≤a&lt;b&lt;m 满足 3·2ᵃ+2ᵇ≡z (mod 3ᵏ)。是否对每个实数 ε&gt;0，都有 Mₖ≤3^((1/2+ε)k) 对所有充分大的 k 成立？若要反驳，须固定一个 ε&gt;0，在任意大的 k 上找到至少一个无法用该长度表示的单位类。

<details><summary>English statement and starting points</summary>

Open problem, with truth unknown. For each integer k≥2 let Mₖ be the least integer m such that every natural z not divisible by 3 admits integers 0≤a&lt;b&lt;m with 3·2ᵃ+2ᵇ≡z modulo 3ᵏ. Is Mₖ≤3^((1/2+ε)k) for every real ε&gt;0 and all sufficiently large k depending on ε? A refutation requires a fixed ε&gt;0 and at least one unit class missed at that length for arbitrarily large k.

Open, with unknown truth value. Counting pairs gives the lower exponent 1/2, and finite character sums yield an upper exponent 3/4. Try high moments of the representation counts across targets in two ordered position intervals, then seek control of the minimum. Success would shorten a two-position correction after a prescribed binary prefix. A disproof needs missed units at unbounded levels for a fixed margin. A mean or a finite table is insufficient. Coverage alone would not bound all periodic points.

</details>

**如何着手**　本题开放，真值未知。位置对总数给出指数下限 1/2，有限群字符求和可给上限 3/4。可在两个有序位置区间内研究各目标表示数的高阶矩，检查能否控制最小值。正解将缩短指定二进制前缀后的双奇位修正区间。固定余量下无界多层有遗漏才能推翻它。仅控制平均数或有限层不够，覆盖本身也不能推出周期点有界。

**已知切入点与缺口**

真值未知。必须有 binom(M_k,2)≥q_k，所以指数至少 1/2。census-double-correction 给出上限 3/4。可先研究在两个有序区间内解数相对其平均值的高阶矩，再估计最大偏差。平均值为正不足以排除个别遗漏。反驳需要固定 η>0 和任意大的 k，使长度 ⌊3^{(1/2+η)k}⌋ 下仍有单位未覆盖。即使上界成立，也只解决两奇位修正。

有限复查可按 b 递增，先加入当前所有 $0\le a<b$ 的余类。首次覆盖 $2\cdot3^{k-1}$ 个单位时记录 $b+1$。对 $k=2,\ldots,12$ 依次得到 6、8、15、30、56、135、199、447、756、1548、2429。$M_k$ 总存在，取 a=0 后让 b 扫过一整个正周期即够。两奇位贡献在指定前缀后为 $3\cdot2^a+2^b$，所需右端为 $2^m y-9T^h c$，故覆盖可以直接用于真实迭代。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∃ m : ℕ, (m : ℝ) ≤ Real.rpow (3 : ℝ) (((1 : ℝ) / 2 + ε) * (k : ℝ)) ∧ ∀ z : ℕ, z % 3 ≠ 0 → ∃ a b : ℕ, a < b ∧ b < m ∧ Nat.ModEq (3 ^ k) (3 * 2 ^ a + 2 ^ b) z)
~~~

</details>

## census-odd-filter

**同时规定二进制前缀和任意奇模起点类的 Newton 分配**　数学推导　[L-collatz-census-odd-filter](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-census-odd-filter)

快捷映射 T 对偶数减半，对奇数 x 取 (3x+1)/2。Iₙ=[2ⁿ,2ⁿ⁺¹)，Kₙ(x) 数前 n 步的奇输入，零步取 0。前缀 (h,b) 指 h≥0、0≤b&lt;2ʰ。置 ℓ=Kₕ(b)，Cᵦ(m,y) 数第 h+m 行模 2ʰ 余 b、在 h+m 步后到达 y 的起点。取整数 k&gt;ℓ、d=k−ℓ，固定 3ᵏ&lt;y&lt;2·3ᵏ 且 3∤y。取奇整数 c≥1，Q 为 2 模 c·3ᵏ 的乘法阶。对 0≤r&lt;c，令 Gᵣ(m) 为 Cᵦ(m,y) 中起点模 c 余 r 的个数。证明对每个 0≤s&lt;Q，存在非负整数 aᵣᵢ，使对所有 r 和 t≥0 有 Gᵣ(s+tQ)=Σ\_{i=0}^d aᵣᵢ binom(t,i)。并证 aᵣ𝑑≤Q^(d−1)，2·3^(k−1) 倍的 aᵣ𝑑 对 r 的总和为 Qᵈ。若 c 是 3 的非负整数次幂，每个 aᵣ𝑑 均达上界。

<details><summary>English statement and starting points</summary>

Let T halve even inputs and send odd x to (3x+1)/2. Put Iₙ=[2ⁿ,2ⁿ⁺¹) and let Kₙ(x) count the odd inputs in the first n steps from x, with K₀(x)=0. A prefix (h,b) has h≥0 and 0≤b&lt;2ʰ. Write ℓ=Kₕ(b) and let Cᵦ(m,y) count starts in row h+m congruent to b modulo 2ʰ and reaching y after h+m steps. Take an integer k&gt;ℓ, put d=k−ℓ and fix 3ᵏ&lt;y&lt;2·3ᵏ with 3 not dividing y. Take an odd integer c≥1 and let Q be the multiplicative order of 2 modulo c·3ᵏ. For 0≤r&lt;c let Gᵣ(m) count those starts in Cᵦ(m,y) congruent to r modulo c. Show that for each 0≤s&lt;Q there are nonnegative integers aᵣᵢ such that Gᵣ(s+tQ)=Σ\_{i=0}^d aᵣᵢ binom(t,i) for every such r and every integer t≥0. Prove aᵣ𝑑≤Q^(d−1) and that 2·3^(k−1) times the sum of aᵣ𝑑 over r is Qᵈ. Each aᵣ𝑑 attains this bound if c is a nonnegative integer power of 3.

A binary prefix alone becomes an odd-modulus filter on the shifted interval after the prefix. Here the original start also carries an independent odd-modulus constraint. Write x=b+2ʰv, preserve the residue of v in the endpoint formula modulo c·3ᵏ and group by occupied period blocks. Check factors of 3 in c and the total mass of the top coefficients. A vanishing top coefficient for one general odd-modulus class would not contradict the result.

</details>

**如何着手**　单独固定二进制低位时，前缀后即可转成相应奇数倍区间里的一个奇模筛选。这里又对原起点指定独立的奇模信息。可先令 x=b+2ʰv，把 v 的剩余类保留在模 c·3ᵏ 的终点公式中，再按占用的整周期块数分组。须核对 c 含 3 因子的情形和最高系数总和。一般奇模下某一类的最高系数为零并不违反结论。

**纸面推导**

记 q_k=2·3^{k−1}，d=k−ℓ。写 x=b+2^h v，B=T^h b。指定 x≡r (mod c) 等价于指定 v≡v_r=2^{−h}(r−b) (mod c)。把后段同余提升为
$$
 2^m y\equiv3^d B+3^k v_r+\sum_{i=1}^d3^{d-i}2^{a_i}\pmod {c\,3^k}.
$$
必要性由仿射展开。充分性先降到 3^k 得真实终点，再用原等式与提升同余相减得到 v≡v_r。故可按 Q 长度分块，照前言的删空块论证选取非空长块，得到非负整数展开。

最高项的前 d−1 个奇位各有 Q 种选择。最后一个若存在，则在一个 Q 块内唯一，故给出所述上界。合并全部 r 后只需模 3^k 匹配，最后一块恰有 Q/q_k 个选择，得总和。若 c=3^a，提升后的待匹配量总是单位，2 的幂遍历全部单位，因此每个 r 都达到上界。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); let K : ℕ → ℕ → ℕ := fun n x => (W n x).card; let U : ℕ → ℕ → Prop := fun k y => 3 ^ k < y ∧ y < 2 * 3 ^ k ∧ y % 3 ≠ 0; let q : ℕ → ℕ := fun j => if j = 0 then 1 else 2 * 3 ^ (j - 1); let G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := fun h b m y c r => ((I (h + m)).filter (fun x => x % (2 ^ h) = b ∧ Tn (h + m) x = y ∧ x % c = r)).card; ∀ h b k y : ℕ, b < 2 ^ h → K h b < k → U k y → ∀ c Q : ℕ, c % 2 = 1 → 0 < Q → Nat.ModEq (c * 3 ^ k) (2 ^ Q) 1 → (∀ j : ℕ, 0 < j → j < Q → ¬ Nat.ModEq (c * 3 ^ k) (2 ^ j) 1) → ∀ s : ℕ, s < Q → (let d := k - K h b; ∃ a : ℕ → ℕ → ℕ, (∀ r : ℕ, r < c → a r d ≤ Q ^ (d - 1) ∧ ∀ t : ℕ, G h b (s + t * Q) y c r = ∑ i ∈ Finset.range (d + 1), a r i * Nat.choose t i) ∧ q k * (∑ r ∈ Finset.range c, a r d) = Q ^ d ∧ ((∃ v : ℕ, c = 3 ^ v) → ∀ r : ℕ, r < c → a r d = Q ^ (d - 1))))
~~~

</details>

## census-marked-time

**指定终点余字中奇输入时刻和的 Newton 公式**　数学推导　[L-collatz-census-marked-time](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-census-marked-time)

快捷映射 T 对偶数减半，对奇数 x 取 (3x+1)/2。Iₙ=[2ⁿ,2ⁿ⁺¹)，Kₙ(x) 数前 n 步的奇输入，零步取 0。前缀 (h,b) 指 h≥0、0≤b&lt;2ʰ。置 ℓ=Kₕ(b)，Cᵦ(m,y) 数第 h+m 行模 2ʰ 余 b、在 h+m 步后到达 y 的起点。取整数 k&gt;ℓ、d=k−ℓ，固定 3ᵏ&lt;y&lt;2·3ᵏ 且 3∤y。对 Cᵦ(m,y) 中每个起点 x，取满足 0≤i&lt;m 且 T^(h+i)x 为奇数的所有 i 之和。将这些和对所选起点再求和，记为 M(m)。令 q=2·3^(k−1)。证明每个 0≤s&lt;q 都有非负整数 a₀,…,a\_(d+1)，使任意整数 t≥0 满足 M(s+tq)=Σ\_{i=0}^{d+1} aᵢ binom(t,i)，且 a\_(d+1)=binom(d+1,2)qᵈ。

<details><summary>English statement and starting points</summary>

Let T halve even inputs and send odd x to (3x+1)/2. Put Iₙ=[2ⁿ,2ⁿ⁺¹) and let Kₙ(x) count the odd inputs in the first n steps from x, with K₀(x)=0. A prefix (h,b) has h≥0 and 0≤b&lt;2ʰ. Write ℓ=Kₕ(b) and let Cᵦ(m,y) count starts in row h+m congruent to b modulo 2ʰ and reaching y after h+m steps. Take an integer k&gt;ℓ, put d=k−ℓ and fix 3ᵏ&lt;y&lt;2·3ᵏ with 3 not dividing y. For every start x counted by Cᵦ(m,y), sum all i with 0≤i&lt;m and T^(h+i)x odd. Write M(m) for the sum of these sums over all selected starts. Put q=2·3^(k−1). Prove that for every 0≤s&lt;q there are nonnegative integers a₀,…,a\_(d+1) such that M(s+tq)=Σ\_{i=0}^{d+1} aᵢ binom(t,i) for every integer t≥0 and a\_(d+1)=binom(d+1,2)qᵈ.

The known Newton expansion counts suffixes hitting an endpoint. Inserting empty blocks changes odd-input times. Replace a time weight by the number of ordered markings and classify blocks containing odd positions or marks. Check overlaps when the extra marked position is also odd, and include t=0. The exact leading coefficient permits comparison with the unweighted count. A fixed-layer mean time still gives no uniform estimate for growing layers.

</details>

**如何着手**　已有 Newton 展开只数命中末点的余字。奇输入出现的时刻会随空块插入而改变，可把时刻的权重改成有序标记的数量，再按含奇位或标记的整周期块数分类。要核对额外标记也是奇位时的重合和 t=0。给出最高系数才能比较时刻和与单纯命中数。固定层下的时刻均值还不足以推出增长层的一致界。

**纸面推导**

对每条计入的余字，额外标出一个奇位 a_i 和一个严格早于它的任意位置 j，恰有 Σa_i 种标法。分一个短块及 t 个整块。称含任一奇位或标记 j 的整块为占用块。删空块不改变终点同余及标记先后，故指定 i 个占用块的计数与所选块号无关，给出非负 Newton 展开，最多占 d+1 块。

满 d+1 块时，d 个奇位和额外标记各占一块。选择额外标记块和被标奇位块的有序先后关系，共 binom(d+1,2) 种。标记块内 j 任取 q 种。其余 d 块按最高项规则总有 q^{d−1} 个成功位置组合，得到所述系数。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); let K : ℕ → ℕ → ℕ := fun n x => (W n x).card; let U : ℕ → ℕ → Prop := fun k y => 3 ^ k < y ∧ y < 2 * 3 ^ k ∧ y % 3 ≠ 0; let q : ℕ → ℕ := fun j => if j = 0 then 1 else 2 * 3 ^ (j - 1); ∀ h b k y : ℕ, b < 2 ^ h → K h b < k → U k y → ∀ s : ℕ, s < q k → (let d := k - K h b; let M : ℕ → ℕ := fun m => ∑ x ∈ (I (h + m)).filter (fun x => x % (2 ^ h) = b ∧ Tn (h + m) x = y), (∑ i ∈ W m (Tn h x), i); ∃ a : ℕ → ℕ, a (d + 1) = Nat.choose (d + 1) 2 * q k ^ d ∧ ∀ t : ℕ, M (s + t * q k) = ∑ i ∈ Finset.range (d + 2), a i * Nat.choose t i))
~~~

</details>

## census-prefix-boxes

**任意二进制前缀的逐终点二项式夹逼**　数学推导　[L-collatz-census-prefix-boxes](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-census-prefix-boxes)

快捷映射 T 对偶数减半，对奇数 x 取 (3x+1)/2。Iₙ=[2ⁿ,2ⁿ⁺¹)，Kₙ(x) 数前 n 步的奇输入，零步取 0。前缀 (h,b) 指 h≥0、0≤b&lt;2ʰ。置 ℓ=Kₕ(b)，Cᵦ(m,y) 数第 h+m 行模 2ʰ 余 b、在 h+m 步后到达 y 的起点。取 k&gt;ℓ、d=k−ℓ，qⱼ=2·3^(j−1)，Q=q\_(ℓ+2)，L=min(Q,⌈4(2+ln Q)Q^(3/4)⌉)。若 d=1 取 E=q\_(ℓ+1)−1，否则 E=3(d−2)+40L。证明对所有 m≥0 和 3ᵏ&lt;y&lt;2·3ᵏ、3∤y，有 binom(max(m−E,0),d)≤qₖ Cᵦ(m,y)≤binom(m+E,d)，其中 binom 为二项式系数。

<details><summary>English statement and starting points</summary>

Let T halve even inputs and send odd x to (3x+1)/2. Put Iₙ=[2ⁿ,2ⁿ⁺¹) and let Kₙ(x) count the odd inputs in the first n steps from x, with K₀(x)=0. A prefix (h,b) has h≥0 and 0≤b&lt;2ʰ. Write ℓ=Kₕ(b) and let Cᵦ(m,y) count starts in row h+m congruent to b modulo 2ʰ and reaching y after h+m steps. Let k&gt;ℓ, d=k−ℓ, qⱼ=2·3^(j−1), Q=q\_(ℓ+2) and L=min(Q,⌈4(2+ln Q)Q^(3/4)⌉). Take E=q\_(ℓ+1)−1 when d=1 and E=3(d−2)+40L otherwise. For every integer m≥0 and 3ᵏ&lt;y&lt;2·3ᵏ with 3 not dividing y prove binom(max(m−E,0),d)≤qₖ Cᵦ(m,y)≤binom(m+E,d), where binom denotes a binomial coefficient.

Read the last d−2 odd positions backwards and reserve two positions for correction. Partition 0≤a&lt;b&lt;r into rectangles between blocks and triangles inside blocks. For short rectangles try a character estimate on the unit group. For a full block followed by a partial one, count which b allow an earlier a. Weight the inverse choices by their ranks and check the normalization qₖ. A fixed-layer Newton leading term is insufficient when layers grow. A counterexample must use an actual endpoint in the required unit band.

</details>

**如何着手**　逆向先取 d−2 个奇位，保留两个奇位做校正。试把三角形 0≤a&lt;b&lt;r 切成跨块矩形和块内三角形。短矩形可借用单位群字符估计，跨整周期与末尾短块时要直接数哪些 b 允许前位 a。最后按合法间距的秩给逆向选择加权，核对 qₖ 的归一化。固定层的 Newton 主项不能当作随层增长的界。反例需给出满足开带和单位条件的真实终点。

**纸面推导**

若 d=1，余字的唯一奇位需在 m 个位置中匹配指定的单位指数类，计数乘 $q_{\ell+1}$ 与 m 的距离至多 $q_{\ell+1}-1$。以下设 d≥2。

**两位置的三角形。** 写 $Q=q_{\ell+2}$，且下文使用 $\binom{n}{2}=0$ 当 $n<2$。对任意模 $3^{\ell+2}$ 的单位 z，记 $F(r)$ 为 $0\le a<b<r$ 满足 $3\cdot2^a+2^b\equiv z$ 的对数。先证
$$
 |QF(r)-\tbinom r2|\le 12L(r+L).
$$
当 $L=Q$，先定 a，再看后面连续的位置能否匹配 b 的唯一允许类，每个 a 在乘 Q 后的误差至多 Q，足够。以下 $L<Q$。census-double-correction 的字符论证对任何两个长度至多 Q 的整数区间 I、J 同样成立。非零频率界与区间起点和长度无关，两个常数系数分别为 $|I|/Q,|J|/Q$。因此不加先后限制的矩形解数与 $|I||J|/Q$ 相差不超过 $9(2+\ln Q)^2\sqrt Q\le L^2/Q$。

当 r≤Q，把位置分成至多 r/L+1 个连续块，每块长至多 L。对 b 的每一块，a 属于全部更早块组成的一个连续区间时，误差至多 $L^2/Q$。a 也在同一块时，只取 a<b 的解数至多是整块矩形的解数，后者至多 $2L^2/Q$。该三角形的基准值也不超过 $L^2/Q$，故这里绝对误差至多 $2L^2/Q$。相加后乘 Q，得到 $3L(r+L)$。

一般写 $r=vQ+s,0\le s<Q$，按 v 个整周期块和末尾短块分组。同一块的总误差乘 Q 至多 $3L(r+(v+1)L)$。跨两个整块时，对于每个 a 恰有一个 b，误差为零。跨一个在前整块和末尾短块时，给定 b，在整块中有 3 个 a 当且仅当 $z-2^b$ 被 3 整除但不被 9 整除，其他情形没有。因为除以 3 后 2 的指数周期变为 Q/3。每 6 个连续的 b 中恰好两个满足条件，故该矩形解数与 s 相差至多 6，包括 $\ell=0$。全部乘 Q 后的误差至多 $6vQ$。结合 $vL\le r$ 及 $L\ge1$ 即得所称的界。于是
$$
 \binom{\max(0,r-40L)}2\le QF(r)\le\binom{r+40L}2 .
$$
上界直接展开，下界在 $r\le40L+1$ 时显然，否则两个二项式之差为 $40Lr-20L(40L+1)$，大于 $12L(r+L)$。

**其余位置。** 从末点 y 逆向依次读最后 $p=d-2$ 个奇位。若当前终点为 v，最末奇位到末端的正距离为 g，消去此位得到新终点 $(2^g v-1)/3$。因仍有奇位，这必须是整数单位。具体地，在余字同余中先约去该末位的 2 幂，移去 1，再除以 3，就把模数从 $3^j$ 降到 $3^{j-1}$。反向完全可逆，且每次降后仍有至少两个奇位。每一步所有可用 g 在每个六位块中恰有两个，同奇偶。故第 i 个选择满足 $3i-3\le g\le3i+1$，亦见 gap-rank。

给定 p 个正整数标签 $a_i$，在第 i 步取第 $\lceil a_i/3\rceil$ 个选择，便有 $|g_i-a_i|\le3$，每条合法间距恰有 $3^p$ 种标法。记 $G=\sum g_i$、$A=\sum a_i$。若 $G<m$，余下 $r=m-G$ 位正好对应上段的两奇位同余，目标为 $2^r v-9T^h b$ 的单位类。此时 v 是消去后得到的当前终点，无需假设它在第 $\ell+2$ 层。若 $G\ge m$，取 r=0，计数为零。最终完整字的原始终点 y 在开带内，故同余确实恢复真实终点。

因此 $q_k C_b(m,y)$ 是对所有这些标签求和 $QF(r)$，因为 $3^p Q=q_k$。每项由 $\binom{\max(0,m-E-A)}2$ 与 $\binom{\max(0,m+E-A)}2$ 夹住。上界在 $G\ge m$ 时直接由零贡献成立。对标签求和，相当于再放入两个正整数并限制总和，利用正整数部分和双射得所需两项二项式。p=0 时空标签取一次。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); let K : ℕ → ℕ → ℕ := fun n x => (W n x).card; let C : ℕ → ℕ → ℕ → ℕ → ℕ := fun h b m y => ((I (h + m)).filter (fun x => x % (2 ^ h) = b ∧ Tn (h + m) x = y)).card; let U : ℕ → ℕ → Prop := fun k y => 3 ^ k < y ∧ y < 2 * 3 ^ k ∧ y % 3 ≠ 0; let q : ℕ → ℕ := fun j => if j = 0 then 1 else 2 * 3 ^ (j - 1); let L : ℕ → ℕ := fun q => ⌈4 * (2 + Real.log (q : ℝ)) * Real.rpow (q : ℝ) ((3 : ℝ) / 4)⌉₊; let E : ℕ → ℕ → ℕ := fun l d => if d = 1 then q (l + 1) - 1 else 3 * (d - 2) + 40 * min (q (l + 2)) (L (q (l + 2))); ∀ h b k m y : ℕ, b < 2 ^ h → K h b < k → U k y → (let e := E (K h b) (k - K h b); let d := k - K h b; Nat.choose (m - e) d ≤ q k * C h b m y ∧ q k * C h b m y ≤ Nat.choose (m + e) d))
~~~

</details>
