# 逆间距的分布与局部重数

[全辑索引](../README.md) · [逆间距与短窗里的同步前驱](inverse.md) · [从硬截断到几何加权的逆路径检验](inverse_extra.md)

本页列出数学题面和研究提示。折叠的 Lean 部分是需要证明的命题类型。条件定理只证明显式前提下的结论。

- [替换一个受限逆间距可抵消多少层二项式主项](#inverse-mixed-difference)　数学推导
- [几乎线性深度下逐末点相对误差的非零首项](#inverse-endpoint-bias)　数学推导
- [指定任意多段奇输入数的逐末点乘积估计](#inverse-segment-counts)　数学推导
- [远离中心的短窗内按首个越界位置控制后缀数](#inverse-distant-branches)　数学推导
- [距仿射中心指定半径内的命中数](#inverse-radius-law)　数学推导
- [多个不交短窗的最小占用和有效位长偏移](#inverse-window-shift)　数学推导
- [临界深度下中心格和左邻格能怎样分担主项](#inverse-grid-split)　数学推导
- [任意前缀和三进余类集合共用一个同步窗口](#inverse-common-packet)　数学推导
- [全部单位目标都能命中所需的最短步数有极限斜率](#inverse-plateau-gaps)　数学推导
- [保单位逆路径的最小与最大权重增长率](#inverse-unit-pressure)　数学推导
- [连续逆间距恢复均匀分布的最小块长](#inverse-block-threshold)　等价定理
- [固定块号后逆间距偏移和的分布函数比较](#inverse-offset-comparison)　数学推导

本篇分别处理逆读路径的均匀性、各末点的覆盖成本和窗口中的空间分布。共同的对象是有指定末点的真实整数轨道。目标可以没有正返回，因而这些估计本身没有给出全体正周期点有界。

取快捷步 $T(2u)=u$、$T(2u+1)=3u+2$，$T^0x=x$。下文所有起点和末点均为整数，所有步数为非负整数。令
$$
 I_n=[2^n,2^{n+1})\cap\mathbb N,\qquad N_n(y)=\#\{x\in I_n:T^nx=y\}.
$$
$K_n(x)$ 数时刻 $0\le t<n$ 的奇输入。第 $k$ 层的合格末点指 $k\ge1$、$3^k<y<2\cdot3^k$ 且 $3\nmid y$。单位专指不被 3 整除的正整数。记 $q_k=2\cdot3^{k-1}$，$C(n,k)=\binom nk$，$n<k$ 时取零。$F_3$ 是全体正周期点存在统一上界。

## 统一的三个基本事实

**仿射式与商。** 设 $0\le t_1<\cdots<t_s<n$ 是全部奇输入位置。逐步乘回分母，
$$2^n T^n x=3^s x+\sum_{i=1}^s3^{s-i}2^{t_i}.$$
更精确的整数商恒等式为
$$\lfloor T^n x/3^s\rfloor=\lfloor x/2^n\rfloor.$$
由 $n$ 归纳。若 $x=2^{n+1}a+r$ 且 $0\le r<2^{n+1}$，前 $n$ 步与 $r$ 同奇偶，末差 $2\cdot3^s a$，此处 $s=K_n(x)$。归纳假设给 $T^nr<2\cdot3^s$。再走一步，末差变成 $3^{K_{n+1}(x)}a$，余量严格小于 $3^{K_{n+1}(x)}$，奇支时用 $(3(2\cdot3^s-1)+1)/2<3^{s+1}$。零步显然。故 $x\in I_n$ 且 $s>0$ 时，末点在第 $s$ 层。左端严格是因为末次奇输入的像模 3 为 2，此后保持单位。不同层不交，$s=0$ 只到 1。

**逆间距。** 从当前末点 $z$ 回读距离最近的奇输入，间距 $b\ge1$ 包括奇步本身。前驱为 $u=(2^bz-1)/3$，要求 $2^bz\equiv1\pmod3$；如果之后还要反推奇输入，另要求 $2^bz\not\equiv1\pmod9$。这正是保证 $u$ 为正奇数和在需要时仍是单位的条件。记 $G(k,n,z)$ 为从 $z$ 出发的合法 $k$ 间距串总和至多 $n$ 的条数。余下步数在起点端补成偶输入。正向读奇位置与这个过程互逆，故 $G$ 也等于所有正整数中走 $n$ 步到 $z$ 且奇输入数为 $k$ 的起点数。若 $z=y$ 为第 $k$ 层合格末点，整数商恒等式给 $G(k,n,y)=N_n(y)$。

**秩标签。** 在每个状态对合法间距从小到大编号，自 1 开始。非末次第 $j$ 个合法间距在 $[3j-3,3j+1]$，因为每六个相继位置有两个合格偏移，在六项块中第一个在 1 到 4，第二个在 3 到 6。末次只需一个奇偶类，在 $[2j-1,2j]$。把一条路径的每个秩 $j$ 分别展开成标签 $w(j-1)+1,\ldots,wj$，其中非末次 $w=3$，末次 $w=2$。每条路径正有 $q_k$ 组标签，每个标签与间距差至多 3。标签逐个可唯一解码。以部分和把总和不超过 $u$ 的正标签向量对应到 $\{1,\ldots,u\}$ 的 $k$ 元子集，得
$$\binom{\max(0,n-3k)}k\le q_kG(k,n,z)\le\binom{n+3k}k$$
对所有正单位 $z$ 和 $k\ge1$ 成立。这些事实也可对照公开题 return-quotient、gap-fibre、gap-coding 及 gap-boxes。

**模数与偏移。** 所有间距从正整数起算。用 $z_0=y$，$z_{i+1}=(2^{b_i}z_i-1)/3$ 表示逆读，$0\le i<k$。若要求末次也保单位，会明确说明。把正间距写成 $b_i=Bh_i+v_i$，$1\le v_i\le B$。若 $6\mid B$，则不受总和限制的合法向量可逐步均匀抽取。因为在一个非末次位置有 $B/3$ 个选择，末次有 $B/2$ 个，数目与之前的取值无关。

模 $3^d$ 的单位恰由 $2^a$ 在 $0\le a<q_d$ 中各取一次给出。事实上 $4-1=3$，若 $u-1$ 恰含 $j\ge1$ 个因子 3，则 $u^2+u+1$ 恰含一个，故 $u^3-1$ 恰含 $j+1$ 个。结合模 3 的阶为 2 和单位个数 $q_d$ 即得。可对照 return-units。

## 推导顺序与结果边界

- 从 inverse-mixed-difference 到 inverse-endpoint-bias。一个按单位状态平均为零的函数，在逐步逆读后会不断产生可用的一阶差分。先在混合路径中提取这些差分，再用截断和归纳处理原来的正整数计数。对每个固定 $0<ε<1$ 和 $C>0$，$2≤k≤Cn^{1-ε}$ 时，逐末点相对误差的首项是由末点模 9 决定的非零常数乘 $k/n$，剩余量一致为 $O((k/n)^2)$。inverse-segment-counts 把估计应用到任意分段。
- 从 inverse-distant-branches、inverse-radius-law 到 inverse-window-shift、inverse-grid-split。对长度 $2^m$ 的窗口，单窗极大重数的有效位长为 $l=\min(n,m+\lfloor k\log_2 3\rfloor)$。窗口长度固定时，网格和自由平移可以看到不同的峰值。
- inverse-common-packet 对所有允许的二进制前缀与三进余类集合给出同一窗口中的同步下界。它只用有限秩表和一次校正。inverse-plateau-gaps 和 inverse-unit-pressure 讨论不带前缀的极值成本和带权增长率。
- inverse-block-threshold 和 inverse-offset-comparison 讨论固定每个块号后的分布。这条证明独立于混合差分，不以总间距切口固定为前提。文末另给它对三分之二次幂尺度的应用。

所有结论都没有要求末点位于周期上。固定标记数的极限、带权平均或位置集中，均不能替代真实回返目标上的统一稀疏估计。

## inverse-mixed-difference

**替换一个受限逆间距可抵消多少层二项式主项**　数学推导　[L-collatz-inverse-mixed-difference](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-inverse-mixed-difference)

从不被 3 整除的正整数 z 出发，依次选 k 个正间距 b，每次将当前值 u 换成 (2ᵇu−1)/3，须为不被 3 整除的整数，包括末次。再选 s 个任意正整数，不更新状态。令 A(k,s,n,z) 为全部 k+s 个数之和至多 n 的有序选择数乘以 3ᵏ，空段允许。给定非负整数 n,s 和 1≤k≤s+1，证明 |A(k,s,n,z)−A(k−1,s+1,n,z)|≤3^(k(k+1)/2) binom(max(n−k,0),s)，其中 binom 为二项式系数。

<details><summary>English statement and starting points</summary>

From a positive z not divisible by 3 choose k≥1 successive positive gaps b, each sending u to (2ᵇu−1)/3, required to be integral and not divisible by 3 even at the last step. Append s arbitrary positive integers without updating the state. Let A(k,s,n,z) be 3ᵏ times the number of ordered choices with total at most n. Empty segments are allowed. For integers n,s≥0 and 1≤k≤s+1, prove |A(k,s,n,z)−A(k−1,s+1,n,z)|≤3^(k(k+1)/2) binom(max(n−k,0),s), where binom is the binomial coefficient.

Powers of 2 traverse the units modulo powers of 3. Record length by a formal variable and subtract one free choice from one weighted reverse step. Check the mean of each coefficient over initial units. Show that further reverse steps convert zero mean to cancellation over a period, yielding a first difference at every step. Give the triangular exponent with its stated constant or an admissible violation. This feeds pointwise error expansions. Averaging over initial states alone removes the very discrepancy to be measured.

</details>

**如何着手**　模 3 幂的单位都由 2 的幂遍历。给每个间距配一个记录长度的形式幂级数，把有权逆读一步减掉一次自由选择。先算这个差的系数在单位初态上的均值，再证明继续逆读时，零均值使整周期抵消，每次可抽出一个一阶差分。交付需给出三角指数的常数或合法反例。估计用于逐末点误差展开。只在所有初态上求平均会把需要测量的误差本身抹去。

**纸面推导**

用形式变量 $X$ 记录长度，令 $p=X/(1-X)$，$\mathbf 1$ 为常函数。定义
$$P_b f(z)=3\,{\bf1}_{2^bz\bmod9\in\{4,7\}}f((2^bz-1)/3),\qquad P=\sum_{b\ge1}X^bP_b.$$
不合法时整项直接取零。则 $A(k,s,n,z)$ 是 $P^k\mathbf1\,p^s/(1-X)$ 的 $X^n$ 系数，最后的几何级数表示未花掉的预算。先记
$$D_j=P^{j-1}(P\mathbf1-p\mathbf1),\qquad c_j=3^{j(j+1)/2}.$$
证明 $D_j=(1-X)^j E_j$，其中 $E_j$ 的每个系数均只依赖 $z\bmod 3^{j+1}$，在相应单位上平均为零，且逐系数绝对值不超过 $c_jp^j$。

第一步，$P_b\mathbf1-\mathbf1$ 在模 9 的六个单位上平均为零。对固定 $z$，在 $b=1,\ldots,6$ 中有两个值为 2，余下为 $-1$。两个正项位置奇偶相同、相距至少 2，故全部部分和绝对值至多 3。每六项重复，部分和作系数即得 $E_1$。

设 $f$ 是模 $3^d$ 的单位上的零均值函数。给定 $b$，每个单位 $u\bmod 3^d$ 恰有一个单位 $z\bmod 3^{d+1}$ 满足 $2^bz\equiv1+3u$，故 $P_bf$ 在高一位模数上仍有零均值。反过来固定 $z$，让 $b$ 走完长度 $2\cdot3^d$ 的周期，通过筛选的 $u$ 恰好遍历所有 $2\cdot3^{d-1}$ 个单位，故整周期和为零。任一部分和可用剩余项的负和来算，取较短的一边有
$$\left\|\sum_{b=1}^a P_b f\right\|_\infty\le 3\cdot3^{d-1}\|f\|_\infty.$$
于是 $P/(1-X)$ 的各正次系数作用在这类函数上，范数至多乘 $3^d$，且保持零均值。令 $E_{j+1}=(P/(1-X))E_j$，卷积给出 $c_{j+1}p^{j+1}$ 的界。这就完成归纳。

两计数之差取自 $D_k p^s/(1-X)$。因 $s+1\ge k$，抽出差分后剩下的 $X^s/(1-X)^{s+1-k}$ 系数全非负，故绝对值逐系数受控于
$$c_k p^k X^s/(1-X)^{s+1-k}=c_k X^k p^s/(1-X).$$
取系数即得结论，$n<k$ 时左侧两项为零。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let A : ℕ → ℕ → ℕ → ℕ → ℕ := fun k s n z => let legal : (Fin k → ℕ) → ℕ → Prop := fun b z => ∃ u : ℕ → ℕ, u 0 = z ∧ ∀ i : Fin k, 0 < b i ∧ 2 ^ (b i) * u i.val % 9 ∈ ({4, 7} : Finset ℕ) ∧ u (i.val + 1) = (2 ^ (b i) * u i.val - 1) / 3; let V := (Finset.univ : Finset (Fin k → Fin (n+1))).filter (fun v => legal (fun i => (v i).val) z ∧ (∑ i : Fin k, (v i).val) ≤ n); 3 ^ k * (∑ v ∈ V, Nat.choose (n - ∑ i : Fin k, (v i).val) s); ∀ k s n z : ℕ, 0 < k → k ≤ s + 1 → z % 3 ≠ 0 → let D := 3 ^ (k * (k + 1) / 2) * Nat.choose (n - k) s; A k s n z ≤ A (k-1) (s+1) n z + D ∧ A (k-1) (s+1) n z ≤ A k s n z + D)
~~~

</details>

## inverse-endpoint-bias

**几乎线性深度下逐末点相对误差的非零首项**　数学推导　[L-collatz-inverse-endpoint-bias](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-inverse-endpoint-bias)

快捷映射 T 对偶数减半，对奇数 x 取 (3x+1)/2。取正整数 L≥4，k≤3^(L(L+1)/2)，n≥3^(L+4)k，且 k≥2。给定正整数 z 且 3∤z，令 F 为在 n 步后到达 z、前 n 个输入中恰有 k 个奇数的正整数个数。在 1 至 6 中，使 2ᵇz 模 9 为 4 或 7 的两个 b 记作 r&lt;s。证明 |2·3^(k−1)F/binom(n,k)−1−(7−r−s)k/(2n)|≤400(k/n)²。这里 binom 为二项式系数，z 没有大小限制。

<details><summary>English statement and starting points</summary>

The shortcut map T halves evens and sends odd x to (3x+1)/2. Take integers L≥4, k≤3^(L(L+1)/2) and n≥3^(L+4)k, with k≥2. For any positive integer z not divisible by 3, let F count positive integers reaching z in n steps with exactly k odd inputs among the first n. Let r&lt;s be the two b in 1 through 6 for which 2ᵇz modulo 9 is 4 or 7. Prove |2·3^(k−1)F/binom(n,k)−1−(7−r−s)k/(2n)|≤400(k/n)², where binom is the binomial coefficient. The size of z is unrestricted.

Start with mixed counts of weighted unit-preserving reverse gaps and free positive gaps. Replace one coordinate at a time. Truncate cancellation at the least of the index j, the number of remaining free gaps plus one, and L. Control the remaining prefix by positivity and induction. Compute the first period average separately and handle the last step allowing a multiple of 3. Prove the uniform constant or give a true counterexample. The bound eventually applies at any fixed power of n strictly between zero and one. It does not cover proportional depth.

</details>

**如何着手**　从保留单位的加权逆读与自由正间距的混合计数出发，每次只替换一位。对第 j 个差项用 j、剩余自由位数加一及 L 三者的最小值截断抵消，再用正权归纳控制其余前段。单独计算首位的六项周期平均，以及末次允许 3 的倍数后多出的误差。需给出对所有参数的统一常数或真实反例。固定任意小于 1 的正幂次，层数最多按该幂次增长时最终可用此界。它仍未覆盖正比例深度。

**纸面推导**

沿用 inverse-mixed-difference 中的 $P,p,D_j,c_j$。以下比较均对每个正单位 $z$ 逐点有效。记 $x=k/n$。先证明对于所有 $0\le h\le k$，
$$A(h,k-h,n,z)\le2\binom nk.$$
这里允许 $k=0,1$，只须 $k\le c_L$、$n\ge3^{L+4}k$。固定 $L$ 对 $k$ 作强归纳。零阶显然。正阶时，将生成函数与全自由的差写为
$$\sum_{j=1}^{h} D_j p^{k-j}/(1-X).$$
对第 $j$ 项置 $a=\min(j,k-j+1,L)$。先用前题的抵消估计给出 $D_a p^{k-j}/(1-X)$ 的逐系数绝对值上界 $c_aX^a p^{k-j}/(1-X)$。再施加 $P^{j-a}$，因系数非负可保持比较。因此第 $n$ 项绝对值不超过
$$c_a A(j-a,k-j,n-a,z)\le 2c_a\binom{n-a}{k-a}\le 2c_a x^a\binom nk.$$
归纳所需的 $n-a\ge3^{L+4}(k-a)$ 自动成立，最后一步逐因子比较。

$a=1$ 最多两项。$2\le a<L$ 各至多两项，$a=L$ 至多 $k$ 项。对中间各阶，$c_{a+1}x^{a+1}/(c_ax^a)\le3^{-4}$ 当 $a<L$。尾端用
$$k c_L x^{L-2}\le3^{L(L+1)-(L+4)(L-2)}=3^{8-L}\le81.$$
故所有 $a\ge2$ 的 $c_ax^a$ 之和至多 $(2\cdot27/(1-3^{-4})+81)x^2<136x^2$。总相对误差至多 $12x+272x^2<1$，归纳完成。

**读出首项。** 现在 $k\ge2$。先取 $h=k-1$，这样 $a=1$ 只发生在 $j=1$。记 $d_b=3{\bf1}_{b\bmod6\in\{r,s\}\bmod6}-1$，$u_b=\sum_{j=1}^b d_j$。六项周期的均值为
$$\gamma=\frac{3(7-r)+3(7-s)-21}{6}=\frac{7-r-s}{2}.$$
这是 $u_b$ 的平均值。$|u_b|\le3$，$|\gamma|\le3/2$，故 $u_b-\gamma$ 的全部部分和绝对值至多 27。写 $\sum_{b\ge1}u_bX^b=\gamma p+(1-X)V$，则 $|V|$ 逐系数至多 $27p$。因此 $D_1p^{k-1}/(1-X)$ 的主项是 $\gamma p^k$，余项逐系数由 $27(1-X)p^k$ 控制。这里用到 $(1-X)p^{k-1}$ 系数非负。取第 $n$ 项，主项是 $\gamma\binom{n-1}{k-1}$，余项至多 $27\binom{n-2}{k-2}$。

**末次仅要求整数。** 定义 $J(z)=2\sum_{b\ge1,\ 2^bz\equiv1\bmod3}X^b$。则 $q_kF$ 是 $P^{k-1}J/(1-X)$ 的第 $n$ 项，因逆读双射且 $x_0\le 2^nz$ 对任一起点 $x_0$ 自动成立。还要处理 $P^{k-1}(J-p\mathbf1)/(1-X)$。在单位状态 $u$ 上，$(J-p\mathbf1)/(1-X)$ 的偶次系数为零，奇次系数按 $u\bmod3=1,2$ 分别为 $-1,+1$。施加一次 $P$，在求某一总长系数时，所有通过筛选的 $b$ 同奇偶，且每完整六项里两个更新值模 3 分别为 1 和 2，贡献相消。剩余不足六项的总贡献绝对值至多 3。零、一次系数为零。再施加 $P^{k-2}$ 并用归纳所得结论，末次误差至多 $3A(k-2,0,n-2,z)\le6\binom{n-2}{k-2}$。

合并后相对余项至多 $(272+27+6)x^2<400x^2$。由于 $r,s$ 同奇偶，$\gamma$ 不为零。例如 $z\equiv2\bmod9$ 给 $\gamma=3/2$，而 $z\equiv7\bmod9$ 给 $-3/2$。固定任意 $\varepsilon\in(0,1)$ 且 $2\le k\le C n^{1-\varepsilon}$ 时，可取 $L=\lfloor\log_3(n/k)\rfloor-4$。此时 $L$ 至少按 $\varepsilon\log_3 n-O(1)$ 增长，故 $k\le c_L$ 最终成立。特别地，该估计也适用于 $k=O(n^{2/3})$。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let F : ℕ → ℕ → ℕ → ℕ := fun s l z => ((Finset.Icc 1 (2 ^ l * z)).filter (fun x => Tn l x = z ∧ ((Finset.range l).filter (fun j => Tn j x % 2 = 1)).card = s)).card; let q : ℕ → ℕ := fun k => 2 * 3 ^ (k - 1); ∀ n k L z r s : ℕ, 2 ≤ k → 4 ≤ L → k ≤ 3 ^ (L * (L + 1) / 2) → 3 ^ (L + 4) * k ≤ n → z % 3 ≠ 0 → 0 < r → r < s → s ≤ 6 → 2 ^ r * z % 9 ∈ ({4, 7} : Finset ℕ) → 2 ^ s * z % 9 ∈ ({4, 7} : Finset ℕ) → let x : ℝ := (k : ℝ) / (n : ℝ); |((q k * F k n z : ℕ) : ℝ) / (Nat.choose n k : ℝ) - 1 - (7 - (r : ℝ) - (s : ℝ)) / 2 * x| ≤ 400 * x ^ 2)
~~~

</details>

## inverse-segment-counts

**指定任意多段奇输入数的逐末点乘积估计**　数学推导　[L-collatz-inverse-segment-counts](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-inverse-segment-counts)

在自然数上，快捷映射 T 对偶数减半，对奇数 x 取 (3x+1)/2。记 Iₙ=[2ⁿ,2ⁿ⁺¹) 内的整数为第 n 带。按时间顺序取 d 个连续段，从位置 0 开始，长度为正整数 mᵢ，要求每段的奇输入数为非负整数 hᵢ。每段各有一个整数 L≥4，使 hᵢ≤3^(L(L+1)/2)、mᵢ≥3^(L+4)hᵢ。记 n=Σmᵢ，k=Σhᵢ。合格末点 y 满足 3ᵏ&lt;y&lt;2·3ᵏ 且 3∤y，k 为正整数。设 U 为 Iₙ 中 Tⁿx=y 且每段满足要求的起点数。证明 2·3^(k−1)U 除以各段 binom(mᵢ,hᵢ) 的乘积，介于各段 1−13hᵢ/mᵢ 的乘积和 1+13hᵢ/mᵢ 的乘积之间，含两端。binom 为二项式系数。

<details><summary>English statement and starting points</summary>

Use the shortcut map T on natural numbers, halving evens and sending odd x to (3x+1)/2. Let Iₙ be the integers in [2ⁿ,2ⁿ⁺¹). Take d successive time segments starting at position 0 with positive lengths mᵢ and prescribed nonnegative odd-input counts hᵢ. Each segment admits its own integer L≥4 with hᵢ≤3^(L(L+1)/2) and mᵢ≥3^(L+4)hᵢ. Set n=Σmᵢ and k=Σhᵢ. An eligible y satisfies 3ᵏ&lt;y&lt;2·3ᵏ and 3∤y with k a positive integer. Let U count x in Iₙ with Tⁿx=y meeting every prescription. Prove that 2·3^(k−1)U divided by the product of the binomial coefficients binom(mᵢ,hᵢ) lies between the product of the factors 1−13hᵢ/mᵢ and that of the factors 1+13hᵢ/mᵢ, inclusively.

Read the segments backwards from the target. Whenever earlier odd inputs remain, the left state must stay a unit, so use the fully unit-preserving mixed count. Use the ordinary inverse layer on the earliest segment containing an odd input. Check the product normalization and recover the shell by the integer quotient. Include any number of segments and all-even stretches. A counterexample must satisfy each local depth condition. The bound compares odd-position laws at fixed endpoints. The accumulated errors need not vanish and should be assessed for the chosen segment count.

</details>

**如何着手**　从指定末点逐段倒推。只要前面还有奇输入，当前段就须把左端保持为单位，因而可用混合计数中的全保单位估计。最早含奇输入的一段换用普通逆层。核对乘积归一化并用整数商把起点放回指定区间。交付包含任意段数及纯偶段，反例需同时满足每段的深度条件。该界提供奇位置分布的逐末点对照，各段误差累积后未必趋零，需按所用段数另作估计。

**纸面推导**

固定某段长度 $w$、奇输入数 $s$ 及其右端正单位 $z$。若此段以前还须出现奇输入，那么段左端必须是单位，因为正向轨道一经奇输入就永远是单位。由逆读双射，这一段的可选左端数为 $A(s,0,w,z)/3^s$，其中 $A$ 为混合计数，段内未使用的预算补为起点端偶步。由 inverse-endpoint-bias 证明中全保单位的归纳不等式，
$$|A(s,0,w,z)/\binom ws-1|\le12s/w+272(s/w)^2\le13s/w.$$
若此段是正向最早含奇输入的一段，则无须保单位，此时左端数为 $G(s,w,z)$。有 $|q_sG(s,w,z)/\binom ws-1|\le2s/w$，按 $s=1$ 的奇偶类和 $s\ge2$ 的末点误差界分别得出。任意 $s=0$ 的段均只有左端 $2^wz$ 可选，它在需要时仍是单位。

各个局部界对每种实际右端都成立。故从右到左逐层相乘就给出路径数上下界，不要求各段独立。不同路径产生不同起点，因为正向迭代唯一。逆推所得起点均有 $k$ 个奇输入，整数商正好为 1，故正是 $I_n$ 内所求起点。若最早非零段有 $s$ 个奇输入，则归一因子为 $q_s3^{k-s}=q_k$。这就给出全式。

例如固定 $k$，在 $l=\lfloor tn\rfloor$ 切成两段，$0<t<1$。令前段奇输入数为 $i$，余下 $k-i$，则在第 $n$ 步到 $y$ 的带内起点中所占比例为
$$\frac{\binom li\binom{n-l}{k-i}}{\binom nk}(1+O_{k,t}(1/n))\longrightarrow\binom ki t^i(1-t)^{k-i}.$$
此处总计数用同一定理一段的情形。估计对合格末点一致，包括 $i=0,k$。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let q : ℕ → ℕ := fun k => 2 * 3 ^ (k - 1); ∀ d : ℕ, ∀ m h : ℕ → ℕ, (∀ i < d, 0 < m i ∧ ∃ L : ℕ, 4 ≤ L ∧ h i ≤ 3 ^ (L * (L+1) / 2) ∧ 3 ^ (L+4) * h i ≤ m i) → let a : ℕ → ℕ := fun j => ∑ i ∈ Finset.range j, m i; let n := a d; let k := ∑ i ∈ Finset.range d, h i; ∀ y : ℕ, 0 < k → 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 → let U := ((I n).filter (fun x => Tn n x = y ∧ ∀ j < d, ((Finset.Ico (a j) (a (j+1))).filter (fun i => Tn i x % 2 = 1)).card = h j)).card; let V := q k * U * ∏ i ∈ Finset.range d, m i; (∏ i ∈ Finset.range d, (Nat.choose (m i) (h i) * (m i - 13 * h i))) ≤ V ∧ V ≤ ∏ i ∈ Finset.range d, (Nat.choose (m i) (h i) * (m i + 13 * h i)))
~~~

</details>

## inverse-distant-branches

**远离中心的短窗内按首个越界位置控制后缀数**　数学推导　[L-collatz-inverse-distant-branches](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-inverse-distant-branches)

在自然数上，快捷映射 T 对偶数减半，对奇数 x 取 (3x+1)/2。记 Iₙ=[2ⁿ,2ⁿ⁺¹) 内的整数为第 n 带。合格末点 y 满足 3ᵏ&lt;y&lt;2·3ᵏ 且 3∤y，k 为正整数。取非负整数 n,m,a，令 l=min(n,m+⌊log₂(3ᵏ)⌋)。给定非负整数值函数 A，使每个 0≤s&lt;k 和正整数 z 且 3∤z 都有至多 A(s) 个正整数在 l 步后到 z 且前 l 个输入中恰有 s 个奇数。证明 Iₙ 与 [a,a+2ᵐ) 交集中满足 Tⁿx=y 且 2ⁿy/3ᵏ−x≥2ᵐ 的起点数至多为从 r=1 到 k 的 32ʳ A(k−r) 之和。

<details><summary>English statement and starting points</summary>

Use the shortcut map T on natural numbers, halving evens and sending odd x to (3x+1)/2. Let Iₙ be the integers in [2ⁿ,2ⁿ⁺¹). An eligible y satisfies 3ᵏ&lt;y&lt;2·3ᵏ and 3∤y with k a positive integer. Take integers n,m,a≥0 and put l=min(n,m+⌊log₂(3ᵏ)⌋). Suppose A is a nonnegative integer function such that for 0≤s&lt;k and each positive z not divisible by 3, at most A(s) positive integers reach z after l steps with s odd inputs among the first l. Prove that the number of x in Iₙ intersected with [a,a+2ᵐ) satisfying Tⁿx=y and 2ⁿy/3ᵏ−x≥2ᵐ is at most the sum over r=1 through k of 32ʳ A(k−r).

Divide the affine remainder by 3ᵏ to obtain one weighted power of 2 per odd position. Split one window length in weights halving from right to left and classify by the first overspend. Split half the residual similarly and count the segment from the last overspend to the end together. Treat small remainders separately. Prove the branch bound or verify that a proposed counterexample has A valid for every unit. This controls maximal windows at growing depth. Candidate ranges may change from one branch to another.

</details>

**如何着手**　将仿射余项除以 3ᵏ，每个奇位置贡献 2 的幂除以相应的 3 幂。把一份窗长按从右到左减半的权重分配，按第一个超支位置分类。冻结后缀时，再把剩余量的一半按同样方式分配，对最后一个超支位置到段尾一起计数。小余项要另算。给出完整分支界，若主张失效则核实反例的 A 同时控制所有单位。此法用于深度增长时的极大窗口，不能把一次分支的候选区间套到另一支。

**纸面推导**

记 $W=2^m$，$\alpha=\log_2 3$。命中 $y$ 的起点恰有 $k$ 个奇输入，位置为 $t_1<\cdots<t_k$，距离
$$D=2^ny/3^k-x=\sum_{j=1}^k u_j,\qquad u_j=2^{t_j}/3^j.$$
若 $D\ge W$，因 $\sum_{a=1}^k2^{-(k-a+1)}<1$，必有首个 $u_i\ge W2^{-(k-i+1)}$，置 $r=k-i+1$。前 $i-1$ 项的和严格小于 $W2^{-r}$。当 $i>1$ 时 $t_{i-1}<m+\alpha(i-1)<m+\lfloor\alpha k\rfloor$，因此前 $i-1$ 个位置均早于 $l$。

先界定后 $r$ 个位置的可能取值数。递归中已经冻结 $t_{j+1},\ldots,t_k$，还需确定从 $i$ 到 $j$ 的 $p=j-i+1$ 位。无候选就结束，$p=0$ 计一种。否则 $R=\sum_{a\le j}u_a$ 随候选变化小于 $W$，记最小值为 $b$。证明候选后段至多 $2^r 16^p$ 种。

若 $b\le2W$，则 $R\le3W$，所有待定位置均在 $[m+\alpha i-r,m+\alpha j+\log_2 3]$，区间长度 $\alpha p+r<2p+r$，整数至多 $2p+r$ 个。严格递增的选择数不超过 $2^{2p+r}$。

若 $b>2W$，前 $i-1$ 项小于 $W$，故 $i,\ldots,j$ 各项和大于 $b/2$。至少有一个 $d$ 满足 $u_d\ge b2^{-(j-d+2)}$，因为全部阈值之和小于 $b/2$。取最后一个这样的 $d$，置 $h=j-d+1$。余量小于 $2b$，所以 $t_d,\ldots,t_j$ 均在
$$[\log_2 b+\alpha d-h-1,\ \log_2 b+\alpha j+1).$$
区间长度 $\alpha(h-1)+h+2\le3h$，故这一整块至多 $8^h$ 种。冻结后回到同一递归，余 $p-h$ 位。归纳给出分支总数至多 $\sum_{h=1}^p 8^h 2^r 16^{p-h}\le2^r 16^p$。起始 $p=r$，即得 $32^r$ 的界。

最后固定整个后缀。倒推其间所有奇偶步，直到时间 $l'=\min(l,t_i)$，得到唯一可能的状态 $z$。若 $i>1$，它是奇输入后若干步的像，故为单位。若 $i=1$，前段只有一种全偶选择，而 $A(0)\ge1$。对 $i>1$，给每个前段起点乘 $2^{l-l'}$，得到走 $l$ 步到 $z$ 的不同正整数，奇输入数仍为 $i-1$，故至多 $A(i-1)$ 个。形式题计数上限 $2^lz$ 自动满足，因为每步至少保留一半。逐个 $r$ 求和得证。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let F : ℕ → ℕ → ℕ → ℕ := fun s l z => ((Finset.Icc 1 (2 ^ l * z)).filter (fun x => Tn l x = z ∧ ((Finset.range l).filter (fun j => Tn j x % 2 = 1)).card = s)).card; ∀ n m k y a : ℕ, 0 < k → 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 → let l := min n (m + Nat.log 2 (3 ^ k)); ∀ A : ℕ → ℕ, (∀ s z : ℕ, s < k → z % 3 ≠ 0 → F s l z ≤ A s) → let U := ((I n).filter (fun x => a ≤ x ∧ x < a + 2 ^ m ∧ Tn n x = y ∧ 3 ^ k * (x + 2 ^ m) ≤ 2 ^ n * y)).card; U ≤ ∑ r ∈ Finset.Icc 1 k, 32 ^ r * A (k - r))
~~~

</details>

## inverse-radius-law

**距仿射中心指定半径内的命中数**　数学推导　[L-collatz-inverse-radius-law](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-inverse-radius-law)

在自然数上，快捷映射 T 对偶数减半，对奇数 x 取 (3x+1)/2。记 Iₙ=[2ⁿ,2ⁿ⁺¹) 内的整数为第 n 带。合格末点 y 满足 3ᵏ&lt;y&lt;2·3ᵏ 且 3∤y，k 为正整数。取正整数 L≥4，k≤3^(L(L+1)/2)，m≥3^(L+4)k，n≥m 和任意正整数 H。置 l=min(n,m+⌊log₂ H⌋)，令 U 计数 Iₙ 中 Tⁿx=y 且 2ⁿy−3ᵏx&lt;2ᵐH 的 x。证明 |2·3^(k−1)U/binom(l,k)−1|≤120k/l，其中 binom 是二项式系数。允许切口超过整带。

<details><summary>English statement and starting points</summary>

Use the shortcut map T on natural numbers, halving evens and sending odd x to (3x+1)/2. Let Iₙ be the integers in [2ⁿ,2ⁿ⁺¹). An eligible y satisfies 3ᵏ&lt;y&lt;2·3ᵏ and 3∤y with k a positive integer. Take integers L≥4, k≤3^(L(L+1)/2) and m≥3^(L+4)k, with n≥m, and any positive integer H. Put l=min(n,m+⌊log₂ H⌋). Let U count x in Iₙ with Tⁿx=y and 2ⁿy−3ᵏx&lt;2ᵐH. Prove |2·3^(k−1)U/binom(l,k)−1|≤120k/l, where binom is the binomial coefficient. The cutoff may extend beyond the entire band.

The last term of the affine remainder controls the latest odd position. For the upper bound count a complete inverse layer at a slightly larger length. For the converse start with all odd inputs before l. Allocate the cutoff in weights decreasing from right to left and split at the first violation. Check the constant and small depths or give a violation in actual orbit counts. This extends the fixed-depth spatial law to moving depth and handles centers near grid boundaries.

</details>

**如何着手**　仿射余项的最后一项控制最晚奇位置，所以先数一个位长略大的完整逆层作上界。反向从前 l 步已用完全部奇输入的起点出发，把总阈值按从右向左递减的权重分配，按首个违规位置截取后缀。需核实给出的误差系数及小层边界，反例要用真实命中数。结论说明固定层的空间极限如何随层数改变，也给出中心靠近网格边界时的局部估计。

**纸面推导**

以下约定 $q_0=1$，$B(w,s)=\binom ws/q_s$。对 $w\ge m$、$0\le s\le k$ 和每个正单位 $z$，有
$$|G(s,w,z)/B(w,s)-1|\le 2s/w.$$
$s=0$ 显然，$s=1$ 的间距是一个奇偶类，$s\ge2$ 用 inverse-endpoint-bias 和 $s/w\le3^{-8}$ 即得。设 $\alpha=\log_2 3$，$a=m+\log_2H$，$v=k/l$。命中 $y$ 的起点中，全部奇输入都早于 $w\le n$ 的个数为 $G(k,w,2^{n-w}y)$，因为其后全偶，且商恒等式使逆推起点自动落在 $I_n$。

写奇位置为 $t_1<\cdots<t_k$，则 $R=2^ny-3^kx=\sum 3^{k-i}2^{t_i}$。若 $R<2^a$，必有 $t_k<a$。取 $w=\min(n,l+1)$ 便覆盖全部命中，得
$$U\le (1+2v)B(w,k)\le(1+2v)^2 B(l,k),$$
其中 $\binom{l+1}k/\binom lk=(l+1)/(l+1-k)\le1+2v$。

从所有 $t_k<l$ 的命中中扣除 $R\ge2^a$ 者。若超额，必有首个 $i$ 满足 $3^{k-i}2^{t_i}\ge2^{a-r}$，$r=k-i+1$，因为各阈值之和小于 $2^a$。于是后 $r$ 位都在 $[a-r-\alpha(r-1),l)$，其中至多有 $3r$ 个整数，连同次序一起至多 $8^r$ 种选择。每种固定后，逆推到 $t_i$，前面有 $k-r$ 次奇输入。若非全偶，$t_i$ 处状态是单位。前面补偶至 $l$ 步，至多 $2B(l,k-r)$ 个起点，全偶时也成立。利用
$$B(l,k-r)/B(l,k)\le 3^r(k/(l-k+1))^r\le(6v)^r,$$
扣除量不超过 $2B(l,k)\sum_{r\ge1}(48v)^r<98v B(l,k)$。结合下界 $(1-2v)B(l,k)$ 得所求。

例如固定 $k,y$，在所有第 $n$ 步命中 $y$ 的带内起点中等概率抽取。对 $0<t<1$，用 $H=1$ 且 $m=\lfloor tn\rfloor,\lfloor tn\rfloor+1$ 的两个整幂切口夹逼，有 $\Pr(R\le 2^{tn})\to t^k$。$t=1$ 时，取 $m=n,H=1$ 即得趋于 1 的下界，概率本身不超过 1。$t=0$ 时 $R\le1$ 最多只有一个起点，母数趋于无穷。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let q : ℕ → ℕ := fun k => 2 * 3 ^ (k - 1); ∀ n m k y H L : ℕ, 0 < k → 0 < H → m ≤ n → 4 ≤ L → k ≤ 3 ^ (L * (L + 1) / 2) → 3 ^ (L + 4) * k ≤ m → 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 → let l := min n (m + Nat.log 2 H); let U := ((I n).filter (fun x => Tn n x = y ∧ 2 ^ n * y < 3 ^ k * x + 2 ^ m * H)).card; |((q k * U : ℕ) : ℝ) / (Nat.choose l k : ℝ) - 1| ≤ 120 * (k : ℝ) / (l : ℝ))
~~~

</details>

## inverse-window-shift

**多个不交短窗的最小占用和有效位长偏移**　数学推导　[L-collatz-inverse-window-shift](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-inverse-window-shift)

在自然数上，快捷映射 T 对偶数减半，对奇数 x 取 (3x+1)/2。记 Iₙ=[2ⁿ,2ⁿ⁺¹) 内的整数为第 n 带。合格末点 y 满足 3ᵏ&lt;y&lt;2·3ᵏ 且 3∤y，k 为正整数。取正整数 L≥4，k≤3^(L(L+1)/2)，m≥3^(L+4)k，n≥m 及正整数 p。记 l=min(n,m+⌊log₂(3ᵏ)⌋)，B=binom(l,k)/(2·3^(k−1))，binom 为二项式系数。选 p 个两两不交、非负整数起始、长度 2ᵐ 的半开窗口，各数其中属于 Iₙ 且 Tⁿx=y 的整数。证明任意选法总有一窗计数至多 B/p+600kB/l。若 p≤2，存在选法使每一窗计数至少 B/p−1−120kB/(pl)。若 p≥3，每种选法均有一窗计数至多 400kB/l。窗口允许超出 Iₙ。

<details><summary>English statement and starting points</summary>

Use the shortcut map T on natural numbers, halving evens and sending odd x to (3x+1)/2. Let Iₙ be the integers in [2ⁿ,2ⁿ⁺¹). An eligible y satisfies 3ᵏ&lt;y&lt;2·3ᵏ and 3∤y with k a positive integer. Take integers L≥4, k≤3^(L(L+1)/2) and m≥3^(L+4)k, with n≥m and a positive integer p. Set l=min(n,m+⌊log₂(3ᵏ)⌋) and B=binom(l,k)/(2·3^(k−1)), with binom the binomial coefficient. Choose p pairwise disjoint half-open windows of length 2ᵐ with nonnegative integer starts. Count x in each window with x in Iₙ and Tⁿx=y. Prove that every choice has a window with count at most B/p+600kB/l. For p≤2 some choice gives every window count at least B/p−1−120kB/(pl). For p≥3 every choice has a window with count at most 400kB/l. Windows may extend past Iₙ.

The radius estimate counts the central cluster. The geometric branching bound controls points outside it in each window. Use disjointness before averaging for the upper bound. For the lower bound split the ordered cluster and extend the resulting pieces to legal full windows. To disprove the lower bound one must rule out all placements. This distinguishes translated windows from a fixed grid. The gap between l and m matters at square root depth. For three or more windows compare the cluster diameter with their common length using the minimum distance between extreme windows.

</details>

**如何着手**　半径估计给出主簇内的总数，几何分支估计控制单窗留在主簇之外的部分。上界要先利用互不相交，下界则需按次序切分同一簇，并在两端补出合法的整窗。若要推翻下界，须排除全部位置选择。此结论用于区分平移窗口和固定网格。平方根尺度上不能忽略 l 与 m 的差。三窗以上须检查主簇直径与等长限制，特别是最左格与最右格之间的最短距离。

**纸面推导**

设 $W=2^m$，$c=2^ny/3^k$，$v=k/l$。由 inverse-radius-law 取 $H=3^k$，在 $0<c-x<W$ 的带内命中数 $S$ 满足 $|S/B-1|\le120v$。由逆读计数估计，每个单位、任意 $s<k$ 的 $l$ 步重数至多 $2B(l,s)$，这里 $B(l,s)=\binom ls/q_s$，$q_0=1$。可取其整数部分作 inverse-distant-branches 中的 $A(s)$。故任一窗内 $c-x\ge W$ 的命中数至多
$$2B\sum_{r\ge1}(192v)^r<400vB,$$
其中用到 $B(l,k-r)/B\le(6v)^r$ 和 $v\le3^{-8}$。因 $p$ 窗不交，中心点合计至多 $S$，每窗平均不超过 $S/p+400vB$。这就给出所需上界。

所有中心点直径小于 $W$。若三个两两不交的等长窗都切到中心点，最左和最右两个窗内的中心点相隔至少 $W+1$，矛盾。故 $p\ge3$ 时必有一窗至多 $400vB$ 个命中。

若 $p=1$ 且 $S\ge1$，从最小中心点起放一窗即可。若 $p=2$ 且 $S\ge2$，将中心点按升序分成大小为 $\lfloor S/2\rfloor,\lceil S/2\rceil$ 的两组，以第二组首点 $u$ 作分界，取 $[u-W,u)$ 和 $[u,u+W)$。因 $u\ge2^n\ge W$，起点非负。直径条件保证两组各被一个整窗容纳。若 $S<p$，下界非正，任取不交窗口。由 $S\ge(1-120v)B$ 即得结论。

例如固定 $k,y$，取 $m=\lfloor\eta n\rfloor$，$0<\eta<1$。双窗较小计数的最大值除以 $N_n(y)$ 趋于 $\eta^k/2$。深度若增长到 $k^2/m\to c_0>0$ 且 $n\ge m+2k$，则
$$\log\frac{\binom lk}{\binom mk}=\sum_{j=0}^{k-1}\log\left(1+\frac{\lfloor\alpha k\rfloor}{m-j}\right)=\alpha k^2/m+O(k/m+k^3/m^2),\qquad\alpha=\log_2 3.$$
所以单窗极值相对于 $\binom mk/q_k$ 的极限是 $e^{\alpha c_0}$。若 $n=m$，偏移被截断，极限为 1。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let q : ℕ → ℕ := fun k => 2 * 3 ^ (k - 1); ∀ n m k y p L : ℕ, 0 < k → 0 < p → m ≤ n → 4 ≤ L → k ≤ 3 ^ (L * (L + 1) / 2) → 3 ^ (L + 4) * k ≤ m → 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 → let l := min n (m + Nat.log 2 (3 ^ k)); let B : ℝ := (Nat.choose l k : ℝ) / (q k : ℝ); let U : ℕ → ℕ := fun a => ((I n).filter (fun x => a ≤ x ∧ x < a + 2 ^ m ∧ Tn n x = y)).card; let sep : (Fin p → ℕ) → Prop := fun a => ∀ i j : Fin p, i < j → a i + 2 ^ m ≤ a j; (∀ a : Fin p → ℕ, sep a → ∃ i : Fin p, (U (a i) : ℝ) ≤ B / (p : ℝ) + 600 * (k : ℝ) * B / (l : ℝ)) ∧ (p ≤ 2 → ∃ a : Fin p → ℕ, sep a ∧ ∀ i : Fin p, B / (p : ℝ) ≤ (U (a i) : ℝ) + 1 + 120 * k * B / ((p : ℝ) * l)) ∧ (3 ≤ p → ∀ a : Fin p → ℕ, sep a → ∃ i : Fin p, (U (a i) : ℝ) ≤ 400 * k * B / (l : ℝ)))
~~~

</details>

## inverse-grid-split

**临界深度下中心格和左邻格能怎样分担主项**　数学推导　[L-collatz-inverse-grid-split](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-inverse-grid-split)

在自然数上，快捷映射 T 对偶数减半，对奇数 x 取 (3x+1)/2。记 Iₙ=[2ⁿ,2ⁿ⁺¹) 内的整数为第 n 带。合格末点 y 满足 3ᵏ&lt;y&lt;2·3ᵏ 且 3∤y，k 为正整数。置 m=k²，n=m+2k。把非负整数按 ⌊x/2ᵐ⌋ 分格。每格中数出属于 Iₙ 且 Tⁿx=y 的整数，再乘 2·3^(k−1)/binom(m,k)，binom 表示二项式系数。记 b 为 2ⁿy/3ᵏ 所在格，E=exp(log₂ 3)。证明给定任意 ε&gt;0，所有充分大的 k 都满足两点。每个合格 y 在 b,b−1 两格的归一数与某个 (t,E−t) 逐项相差至多 ε，1≤t≤E，其他各格均至多 ε。反过来，每个这样的 t 都能用某个合格 y 达到该误差。

<details><summary>English statement and starting points</summary>

Use the shortcut map T on natural numbers, halving evens and sending odd x to (3x+1)/2. Let Iₙ be the integers in [2ⁿ,2ⁿ⁺¹). An eligible y satisfies 3ᵏ&lt;y&lt;2·3ᵏ and 3∤y with k a positive integer. Put m=k² and n=m+2k. Group nonnegative integers by ⌊x/2ᵐ⌋. Count in each cell the x in Iₙ with Tⁿx=y, then multiply by 2·3^(k−1)/binom(m,k), with binom the binomial coefficient. Let b index the cell of 2ⁿy/3ᵏ and set E=exp(log₂ 3). Prove that for any ε&gt;0, all sufficiently large k satisfy both assertions. For every eligible y the scaled counts in b and b−1 are within ε coordinatewise of some (t,E−t), 1≤t≤E, and every other cell has scaled count at most ε. Conversely every such t is approximated to this accuracy by some eligible y.

The remainder of 2^(n−m)y modulo 3ᵏ sets the distance to the left boundary. Insert it into the radius count and compare binomial coefficients with lengths differing by at most 2k. To realize a split choose the remainder as a power of 2 and solve for an eligible endpoint. Exclude extra limits and approximate the entire segment. A disproof requires failure at fixed precision for arbitrarily large depths. The result explains why a grid with only one leading cell at fixed depth can have two at the critical scale.

</details>

**如何着手**　中心距左边界的距离由 2^(n−m)y 模 3ᵏ 的余数决定。先把该余数放入半径计数，再比较两个位长相差至多 2k 的二项式系数。要实现预定比例，可选余数为合适的 2 的幂，倒解出带内末点。需同时排除额外极限并逼近整段。若反驳须有固定精度在任意大层失败。此结论解释为何同样的固定网格在浅层只能看到一个主格，在临界层却会看到两个。

**纸面推导**

记 $R$ 为 $2^{n-m}y$ 模 $3^k$ 的最小非负余数，则 $1\le R<3^k$。中心 $c=2^ny/3^k$ 落在格 $b$，到其左边界距离恰为 $2^mR/3^k$。所有命中位于 $c$ 左侧，故中心格的条件是 $2^ny-3^kx\le2^mR$。等号可能对应左端整数，改成严格小于最多相差一个点。设 $D=\binom mk/q_k$。因 $m=k^2$，$\binom mk\ge(m/k)^k=k^k$，故 $1/D=o(1)$。

当 $k$ 充分大，取 $L=\lfloor\log_3 k\rfloor-4$ 即满足半径估计的条件。记 $\alpha=\log_2 3$，$d=\lfloor\log_2 R\rfloor$。取 $H=R$，得到中心格的归一数为
$$\frac{\binom{m+d}k}{\binom mk}(1+O(1/k))+O(1/D)=e^{d/k}+o(1).$$
等式对 $0\le d\le\alpha k$ 一致，因为对数为 $\sum_{j<k}\log(1+d/(m-j))=d/k+O(1/k)$。两格合计则用 $H=R+3^k$，同样只差至多一个端点。此时 $d=\alpha k+O(1)$，故合计为 $e^\alpha+o(1)$。右边其他格均无命中，左边更远的格满足 $c-x\ge2^m$，由远窗界每格为 $O(1/k)$，其中换用 $D$ 只损失一个有界因子。于是可以取 $t=e^{d/k}$，$d$ 仍表示原来的中心格参数。

反之给定 $1\le t\le e^\alpha$，置 $j=\lfloor k\log t\rfloor$，这里 $\log$ 为自然对数。$2^j\le3^k$ 且等号不可能。令 $R=2^j$，解 $2^{n-m}y\equiv R\bmod 3^k$。乘子可逆，解为单位，在所需开区间内恰有一个代表。因 $|j/k-\log t|\le1/k$，误差对整段一致趋零。特别地取 $R=1$，左邻格归一数趋于 $e^\alpha-1>0$。

若固定 $k$ 且 $n\ge m\to\infty$，同样的半径估计给主格 $m^k/(q_k k!)+O_k(m^{k-1})$，两格合计有相同主项，故左邻格与更远各格均为 $O_k(m^{k-1})$。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let q : ℕ → ℕ := fun k => 2 * 3 ^ (k - 1); let E := Real.exp (Real.log 3 / Real.log 2); ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 0 < k → let m := k ^ 2; let n := m + 2 * k; let Y : ℕ → Prop := fun y => 3 ^ k < y ∧ y < 2 * 3 ^ k ∧ y % 3 ≠ 0; let b : ℕ → ℕ := fun y => 2 ^ (n - m) * y / 3 ^ k; let U : ℕ → ℕ → ℝ := fun y j => let N := ((I n).filter (fun x => Tn n x = y ∧ x / 2 ^ m = j)).card; ((q k * N : ℕ) : ℝ) / (Nat.choose m k : ℝ); let near : ℕ → ℝ → Prop := fun y t => |U y (b y) - t| ≤ ε ∧ |U y (b y - 1) - (E - t)| ≤ ε; (∀ y : ℕ, Y y → (∃ t : ℝ, 1 ≤ t ∧ t ≤ E ∧ near y t) ∧ (∀ j : ℕ, j ≠ b y → j ≠ b y - 1 → U y j ≤ ε)) ∧ (∀ t : ℝ, 1 ≤ t → t ≤ E → ∃ y : ℕ, Y y ∧ near y t))
~~~

</details>

## inverse-common-packet

**任意前缀和三进余类集合共用一个同步窗口**　数学推导　[L-collatz-inverse-common-packet](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-inverse-common-packet)

在自然数上，快捷映射 T 对偶数减半，对奇数 x 取 (3x+1)/2。记 Iₙ=[2ⁿ,2ⁿ⁺¹) 内的整数为第 n 带。合格末点 y 满足 3ᵏ&lt;y&lt;2·3ᵏ 且 3∤y，k 为正整数。给定 n≥m≥0。证明有一个非负整数 a，对下列全部选择同时有效。取 h,d≥0，0≤b&lt;2ʰ，i 为 b 前 h 步的奇输入数，要求 i&lt;k。令 D=3ᵈ，R 为模 D 的任一余类集合。数出 Iₙ 与 [a,a+2ᵐ) 交集中模 2ʰ 余 b、模 D 属 R、Tᵐx=2^(n−m)y 且 Tⁿx=y 的 x。对每个长度 k−i−1、分量在 0 至 m 的整数向量，把各分量 j 的费用 6⌊j/2⌋+4+2(j mod 2) 相加得 P，置 w=⌊max(m−h−P,0)/(2·3ⁱ)⌋。证明计数至少为对所有向量求和的 ⌊w/D⌋|R|+max(0,(w mod D)+|R|−D)，空向量计一次。

<details><summary>English statement and starting points</summary>

Use the shortcut map T on natural numbers, halving evens and sending odd x to (3x+1)/2. Let Iₙ be the integers in [2ⁿ,2ⁿ⁺¹). An eligible y satisfies 3ᵏ&lt;y&lt;2·3ᵏ and 3∤y with k a positive integer. Given integers n≥m≥0, prove that one integer a≥0 works for all the following choices. Take h,d≥0 and 0≤b&lt;2ʰ with i&lt;k odd inputs in the first h steps from b. Put D=3ᵈ and take any set R of residue classes modulo D. Count x in Iₙ intersected with [a,a+2ᵐ) congruent to b modulo 2ʰ, lying in R modulo D, with Tᵐx=2^(n−m)y and Tⁿx=y. For each integer vector of length k−i−1 with entries from 0 to m, let P sum the costs 6⌊j/2⌋+4+2(j mod 2) over its entries j and put w=⌊max(m−h−P,0)/(2·3ⁱ)⌋. Prove the count is at least the sum over all vectors of ⌊w/D⌋|R|+max(0,(w mod D)+|R|−D). Include the empty vector once.

Reverse k−i−1 unit-preserving gaps by rank from the target at time m and reserve one odd input for correction. Use the prefix shift formula to find a congruence modulo 3^(i+d+1) for its position exponent. The exponents for the ternary classes lie in one class modulo 2·3ⁱ. Count complete cycles there and bound the least occupancy of the final part. Supply one window for all choices with distinguishable starts. A counterexample must rule out every common window. The bound tests prefix and residue filters without assuming a return.

</details>

**如何着手**　从第 m 步目标按秩倒走 k−i−1 个保单位间距，给剩下的一次奇输入留出校正位置。用前缀平移公式写出其位置指数对模 3^(i+d+1) 的同余。不同三进余类对应的指数同属一个模 2·3ⁱ 的类，再在这个类中估计完整周期和末段最低占用。须给各选择同一个窗口和可区分的起点。反例也须排除所有窗口。该界可检验按前缀或余类筛除前驱的策略，无须假定末点回返。

**纸面推导**

记 $z=2^{n-m}y$，$s=k-i-1$，$p=2\cdot3^i$。从 $z$ 倒推 $s$ 个保单位间距。每个分量 $j$ 选从 0 起编号的第 $j$ 个合法间距。每六项有两种选择，位置分别至多为 4 和 6，所以总间距 $G\le P$。记当前单位为 $u$。若 $w=0$ 则该向量没有下界贡献，以下设 $w\ge1$。前缀之后尚有 $L=m-h-G\ge pw$ 步，要安排一次奇输入通向 $u$。

记 $B=T^hb$。任意 $x=b+2^h A$，$A\ge0$，都有 $T^hx=B+3^i A$，因为同余起点逐步保持同一奇偶选择。每个允许的模 $D$ 余类 $r$ 唯一指定 $A\equiv A_r=(r-b)2^{-h}\bmod D$，这些 $A_r$ 两两不同。取 $0\le v<L$，令
$$2^v\equiv 2^Lu-3B-3^{i+1} A_r\pmod{3^{i+d+1}}.$$
右边为单位，故每个 $r$ 对应一个模 $pD$ 的指数类。不同 $r$ 给出不同的类，且全都在同一个模 $p$ 的类中，因为右侧模 $3^{i+1}$ 相同。当 $R$ 为空结论直接成立。在 $[0,L)$ 中这个共同的类至少有 $w$ 个位置，按升序每 $D$ 个恰好遍历该类的全部提升。前 $w$ 个中的每个整周期贡献 $|R|$，剩余 $w\bmod D$ 个至少贡献 $\max(0,(w\bmod D)+|R|-D)$。

对每个通过的 $v$，$z'=(2^Lu-2^v)/3$ 为正整数且 $z'\equiv B+3^i A_r\bmod 3^{i+d}$。由整数商公式 $0\le B<3^i$，所以 $A=(z'-B)/3^i$ 是非负整数且模 $D$ 等于 $A_r$。于是 $x=b+2^hA$ 满足所需余类，$T^hx=z'$。因 $2^{L-v}u-1$ 为奇数，接下来先有 $v$ 个偶输入，然后一次奇输入，余下 $L-v-1$ 次偶输入，正好到 $u$。拼接逆推部分，到第 $m$ 步共 $k$ 次奇输入并到达 $z$，之后全偶到 $y$。从正向轨道可恢复最后 $s$ 次奇输入的间距和秩，再恢复 $v$，故各贡献无重复。

由整数商恒等式 $x\in I_n$。对所有选择，$c=2^ny/3^k$ 相同，且仿射式给 $0<c-x=\sum 2^{t_j}/3^j<2^m$，因所有奇位置均小于 $m$。故可统一取 $a=\lfloor c\rfloor+1-2^m\ge0$。

特别地取 $h=0,d=1,R=\{1,2\}$。剩余预算 $M=\max(0,m-P)$ 时，校正数恰是 $2\lfloor M/6\rfloor+{\bf1}_{M\bmod6\ge4}$。故总下界为 $((X^4+X^6)/(1-X^6))^k$ 里 0 至 $m$ 次系数之和，所有起点都保单位。另取 $d=0,R=\{0\}$，把分量的正秩 $j+1$ 之和限制在 $D'\ge s$ 以内。若 $m\ge h+3D'+s+p$，则因每项费用至多 $3(j+1)+1$，每向量至少贡献一个起点，共至少 $\binom{D'}s$ 个。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let c : ℕ → ℕ := fun j => 6 * (j / 2) + 4 + 2 * (j % 2); ∀ n m k y : ℕ, m ≤ n → 0 < k → 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 → ∃ a : ℕ, ∀ h b d : ℕ, b < 2 ^ h → let i := ((Finset.range h).filter (fun j => Tn j b % 2 = 1)).card; i < k → ∀ R : Finset ℕ, R ⊆ Finset.range (3 ^ d) → let s := k - i - 1; let D := 3 ^ d; let f : ℕ → ℕ := fun w => (w / D) * R.card + ((w % D + R.card) - D); let P : (Fin s → Fin (m+1)) → ℕ := fun u => ∑ j : Fin s, c (u j).val; (∑ u : Fin s → Fin (m+1), f ((m - (h + P u)) / (2 * 3 ^ i))) ≤ ((I n).filter (fun x => a ≤ x ∧ x < a + 2 ^ m ∧ x % (2 ^ h) = b ∧ x % D ∈ R ∧ Tn m x = 2 ^ (n-m) * y ∧ Tn n x = y)).card)
~~~

</details>

## inverse-plateau-gaps

**全部单位目标都能命中所需的最短步数有极限斜率**　数学推导　[L-collatz-inverse-plateau-gaps](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-inverse-plateau-gaps)

快捷映射 T 对偶数减半，对奇数 x 取 (3x+1)/2。对每个非负整数 k，令 gₖ 为使每个不被 3 整除的正整数 z 都有正整数起点在 n 步后到 z 且前 n 个输入恰有 k 个奇数的最小非负整数 n。另要求起点不被 3 整除时记最小值为 hₖ。证明两个最小值均存在，gₖ/k 和 hₖ/k 趋于同一个 r=inf\_{j≥1} hⱼ/j，且 r&gt;1、r ln r−(r−1)ln(r−1)≥ln 3。

<details><summary>English statement and starting points</summary>

The shortcut map T halves evens and sends odd x to (3x+1)/2. For each integer k≥0 let gₖ be the least integer n≥0 such that every positive z not divisible by 3 can be reached after n steps from a positive start with exactly k odd inputs among the first n. Let hₖ impose the additional condition that the start is not divisible by 3. Prove both minima exist, that gₖ/k and hₖ/k have common limit r=inf\_{j≥1} hⱼ/j, and that r&gt;1 with r ln r−(r−1)ln(r−1)≥ln 3.

The reverse table modulo 9 supplies a short unit-preserving gap at each unit. Concatenate such strings and then trim the final gap of an ordinary string to compare the two worst budgets. For a lower bound count the units modulo 3ᵏ served by one fixed gap string, and compare with the number of bounded-sum vectors. Prove both convergence and the numerical restriction. A large finite-depth slope alone cannot disprove the limit. This measures uniform coverage. One endpoint may have a much shorter path.

</details>

**如何着手**　模 9 的逆读表给每个单位至少一个保单位的短间距。先拼接这样的逆串，再将普通逆串截去最末一步，比较两个最坏预算。为得下界，核算一个固定间距串能服务几个模 3ᵏ 的单位，和总和受限的间距向量数比较。须证极限存在及其定量限制，有限层的斜率偏大不能反驳极限式。此结论评价统一覆盖方法，单个末点的最短路径可能明显更短。

**纸面推导**

由逆读双射，要求起点为单位等价于末次也保单位，因为剩余的偶步逆推只乘以 2。总长不足时就在起点端补偶。模 9 表中最小保单位间距至多 4，所以 $k\le g_k\le h_k\le4k$，包括 $g_0=h_0=0$。保单位的路径可以继续逆接，故 $h_{i+j}\le h_i+h_j$。而允许末次非单位的 $k+1$ 间距逆串去掉最后一个间距，得到保单位的 $k$ 间距串，因而 $h_k\le g_{k+1}-1$。

固定 $j\ge1$，写 $k=aj+b$，$0\le b<j$，则 $h_k\le ah_j+4j$。除以 $k$ 取上极限，得至多 $h_j/j$，再取下确界即得 $h_k/k$ 的极限为 $r=\inf_{j\ge1}h_j/j$。由 $h_{k-1}+1\le g_k\le h_k$ 得同一极限。

每条固定的 $k$ 间距串只允许一个初态余类模 $3^k$，因为反解 $2^bz\equiv1+3u$ 时已知 $u$ 模 $3^{d-1}$ 即唯一决定 $z$ 模 $3^d$。从末次无约束开始逐步反解，得到的初态是单位。统一覆盖至少需要 $q_k$ 个间距串，因此 $\binom{g_k}k\ge2\cdot3^{k-1}$。特别地 $g_k>k$。对 $p=k/g_k$ 用二项式展开中的单项 $\binom{g_k}kp^k(1-p)^{g_k-k}\le1$，取对数除以 $k$，得
$$\log(2\cdot3^{k-1})/k\le f(g_k/k),\qquad f(t)=t\log t-(t-1)\log(t-1).$$
连续延拓 $f(1)=0$ 后取极限，有 $f(r)\ge\log3>0$，故 $r>1$。因 $f'(t)=\log(t/(t-1))>0$ 且 $f(t)\to\infty$，这等价于 $r$ 至少为 $t^t/(t-1)^{t-1}=3$ 的唯一大于 1 的根。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let ok : Bool → ℕ → ℕ → Prop := fun u k n => ∀ z : ℕ, z % 3 ≠ 0 → ∃ x : ℕ, 0 < x ∧ (u = true → x % 3 ≠ 0) ∧ Tn n x = z ∧ ((Finset.range n).filter (fun i => Tn i x % 2 = 1)).card = k; ∃ g h : ℕ → ℕ, (∀ k : ℕ, IsLeast {n : ℕ | ok false k n} (g k) ∧ IsLeast {n : ℕ | ok true k n} (h k)) ∧ ∃ r : ℝ, 1 < r ∧ Real.log 3 ≤ r * Real.log r - (r-1) * Real.log (r-1) ∧ IsGLB {x : ℝ | ∃ j : ℕ, 0 < j ∧ x = (h j : ℝ) / (j : ℝ)} r ∧ Filter.Tendsto (fun k : ℕ => (g k : ℝ) / (k : ℝ)) Filter.atTop (nhds r) ∧ Filter.Tendsto (fun k : ℕ => (h k : ℝ) / (k : ℝ)) Filter.atTop (nhds r))
~~~

</details>

## inverse-unit-pressure

**保单位逆路径的最小与最大权重增长率**　数学推导　[L-collatz-inverse-unit-pressure](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-inverse-unit-pressure)

固定实数 0&lt;t&lt;1。从不被 3 整除的正整数 y 出发，依次选 k≥1 个正间距 b，每次把 u 换成 (2ᵇu−1)/3，须为不被 3 整除的整数，包括末次。令 Zₖ(y) 为所有合法串的 t 的总间距次幂之和，不限制总长。记 aₖ、bₖ 为 Zₖ(y) 对 y 的下、上确界。证明 aₖ 和 bₖ 的 k 次方根分别趋于正数 u,v，且 u 为所有正阶 aₖ 的 k 次方根的上确界，v 为所有正阶 bₖ 的 k 次方根的下确界，并有 u≤t/(3(1−t))≤v。

<details><summary>English statement and starting points</summary>

Fix 0&lt;t&lt;1. Starting from any positive integer y not divisible by 3, choose k≥1 successive positive gaps b, each sending u to (2ᵇu−1)/3, required to be integral and not divisible by 3 even on the last step. Let Zₖ(y) sum t raised to the total gap over all legal strings without a length cap. Let aₖ and bₖ be its infimum and supremum over y. Prove their kth roots converge to positive limits u and v, respectively. Show that u is the supremum of the positive-index kth roots of aₖ, v is the infimum of those of bₖ, and u≤t/(3(1−t))≤v.

Bound the sums below by paths with short gaps and above by unrestricted geometric series. Split a path after its initial segment and check the direction of multiplication for each extremum. Average over units modulo 3^(k+1) by solving backwards from the two final unit classes modulo 3 for each gap string. Establish the root limits and the bounds from the exact average, or identify a violated assertion. This measures branching of the unit-preserving inverse tree. The average need not describe every endpoint.

</details>

**如何着手**　从短间距构造和无约束几何级数取得正下界与收敛上界。按前段拆开一条路径，比较极值的乘法方向。为定位两个极限，在模 3^(k+1) 的单位上平均，固定间距后从末状态模 3 的两种取值反解。需给出根极限和精确平均带来的夹逼，或指出违反某项的参数。它评价保单位逆树分支的增长，不能把平均值直接当成每个末点的增长率。

**纸面推导**

每条固定间距串的合法性只取决于 $y\bmod 3^{k+1}$。事实上，指定完成 $j$ 步后的单位余类模 $3^{k+1-j}$，按给定的前 $j$ 个间距，反向逐次解 $2^bz\equiv1+3u$。每次唯一确定高一位模数的单位类。正向再读，整除成立，更新后的同余精度恰少一位，且每个整数更新值为正。因此取 $j=k$ 时，末状态模 3 分别为 1、2，恰对应两个初始余类。极值在有限表上取到。

每步都有不超过 4 的保单位间距。故 $t^{4k}\le a_k\le b_k\le(t/(1-t))^k$，右侧取全体无约束串，保证绝对收敛。将串按前 $i$ 位和之后的 $j$ 位拆分，前段末状态仍为单位，后段权和夹在 $a_j,b_j$ 之间。得 $a_{i+j}\ge a_i a_j$ 和 $b_{i+j}\le b_i b_j$。取对数，写 $k=dj+r$，$0\le r<j$，有 $\log a_k\ge d\log a_j+\log a_r$、$\log b_k\le d\log b_j+\log b_r$，零阶权均为 1。除以 $k$ 后令 $k$ 趋于无穷，再对固定的 $j$ 分别取上、下确界，得到所需极限和极值公式。

最后在全部 $2\cdot3^k$ 个单位上平均，每个正间距串以比例 $3^{-k}$ 通过筛选，故精确平均为 $(t/(3(1-t)))^k$。取根得夹逼。

两个不等号都可能严格。由覆盖斜率题的熵下界，$r>3/2$，因为 $f(3/2)=\log(3\sqrt3/2)<\log 3$。挑选最短保单位总长恰为 $h_k$ 的初态，$t<1/2$ 时把每串拆成 $(2t)^{\text{总长}}(1/2)^{\text{总长}}$，无约束后因子求和为 1，故 $u\le(2t)^r$。而取初态 $y\equiv-1\bmod3^{k+1}$，全 1 间距均合法，故 $v\ge t$。例如 $t=1/128$ 时 $(2t)^{3/2}=1/512<t/(3(1-t))<t$。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (∀ t : ℝ, 0 < t → t < 1 → let Z : ℕ → ℕ → ℝ := fun k y => let legal : (Fin k → ℕ) → ℕ → Prop := fun b z => ∃ u : ℕ → ℕ, u 0 = z ∧ ∀ i : Fin k, 0 < b i ∧ 2 ^ (b i) * u i.val % 9 ∈ ({4, 7} : Finset ℕ) ∧ u (i.val + 1) = (2 ^ (b i) * u i.val - 1) / 3; ∑' b : Fin k → ℕ, if legal b y then t ^ (∑ i : Fin k, b i) else (0 : ℝ); let a : ℕ → ℝ := fun k => sInf {x : ℝ | ∃ y : ℕ, y % 3 ≠ 0 ∧ x = Z k y}; let b : ℕ → ℝ := fun k => sSup {x : ℝ | ∃ y : ℕ, y % 3 ≠ 0 ∧ x = Z k y}; let root : (ℕ → ℝ) → ℕ → ℝ := fun f k => f k ^ ((1 : ℝ) / (k : ℝ)); ∃ u v : ℝ, 0 < u ∧ u ≤ t / (3 * (1-t)) ∧ t / (3 * (1-t)) ≤ v ∧ IsLUB {x : ℝ | ∃ k : ℕ, 0 < k ∧ x = root a k} u ∧ IsGLB {x : ℝ | ∃ k : ℕ, 0 < k ∧ x = root b k} v ∧ Filter.Tendsto (root a) Filter.atTop (nhds u) ∧ Filter.Tendsto (root b) Filter.atTop (nhds v))
~~~

</details>

## inverse-block-threshold

**连续逆间距恢复均匀分布的最小块长**　等价定理　[L-collatz-inverse-block-threshold](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-inverse-block-threshold)

给定正整数 L 和正的 6 倍数 B。证明 2·3^(L+1) 整除 B 当且仅当以下结论对任意 k≥1 成立。从正整数 y 出发，3∤y。逆读 k 次，每次用正间距 b 将 z 换成 (2ᵇz−1)/3，须为整数，除最后一次外仍须不被 3 整除。给定任意非负整数 hᵢ，位置从 0 到 k−1，写 bᵢ=Bhᵢ+vᵢ，1≤vᵢ≤B。在全部合法向量中等概率选取，不限总长。任何不含位置 0 且不含连续 L+1 个位置的集合上，所选偏移 vᵢ 都独立均匀分布在 1 至 B。

<details><summary>English statement and starting points</summary>

For positive L and a positive multiple B of 6, prove that 2·3^(L+1) divides B if and only if the following holds for every k≥1. Start at a positive integer y not divisible by 3. At each of k reverse steps a positive gap b sends z to (2ᵇz−1)/3, required to be integral and, except at the last update, not divisible by 3. For arbitrary nonnegative integers hᵢ at positions 0 through k−1 put bᵢ=Bhᵢ+vᵢ with 1≤vᵢ≤B. Sample uniformly from all legal vectors, without a total length cap. On any set avoiding position 0 and runs of L+1 consecutive positions, the offsets vᵢ are independent and uniform on 1 through B.

Powers of 2 enumerate units modulo powers of 3. Leave one random step before each run and trace the precision lost to division by 3 after a prescribed choice. For necessity take L+2 positions and strip off the equal number of last extensions before testing integrality. Prove both directions or exhibit a block length and law violating one direction. The test gives conditional second moments for the sum of offsets. Uniform single coordinates need not remove adjacent covariance.

</details>

**如何着手**　模 3 幂的单位可由 2 的幂依次枚举。先留出每段之前的一步，检查它使更新值均匀到哪一位，再跟踪固定一个偏移并除以 3 消耗的精度。反向可用 L+2 个位置，先抹去末次的等重延长，再检查剩余的每种指定向量能否分到整数个原像。需证两个方向，反例须给出不合预期的块长和分布。此判据用于偏移总和的条件二阶矩，单位置均匀不能保证相邻协方差消失。

**纸面推导**

设 $2\cdot3^{L+1}\mid B$。按导读中的均匀抽样法，在一个选中连续段之前空出一位。固定比该空位更早的所有选择。空位遍历一个整倍数的模 $3^{L+2}$ 单位周期，筛选 $2^bz=1+3u$ 且 $3\nmid u$ 后，更新值在模 $3^{L+1}$ 的单位上均匀。若当前状态在模 $3^d$ 的单位上均匀且 $d\ge2$，对指定非末次偏移，允许比例恰为 $1/3$，允许时抽中概率为 $3/B$。条件于抽中，更新后仍在模 $3^{d-1}$ 的单位上均匀，这是因为每个单位 $u$ 反解 $2^bz\equiv1+3u\bmod 3^d$ 只有一个单位解。若该步恰为末次，允许比例 $1/2$，抽中概率因子 $2/B$。因此任一段每个新指定值的条件概率均为 $1/B$，精度足以支持 $L$ 次指定。逐段相乘得到所求。

反之取 $k=L+2$，选位置 $1,\ldots,L$。末位每次均有 $B/2$ 种延长，可先删掉。剩下 $(B/3)^{L+1}$ 条路径均分到 $B^L$ 个指定值，每份 $B/3^{L+1}$ 必须为整数。结合 $6\mid B$ 得所需整除性。例如 $L=2$ 时，块长 18 虽能给单位置均匀，却不能给这对相邻位置均匀。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (∀ L B : ℕ, 0 < L → 0 < B → 6 ∣ B → ((2 * 3 ^ (L + 1) ∣ B) ↔ (∀ k y : ℕ, 0 < k → y % 3 ≠ 0 → ∀ h : Fin k → ℕ, let V : Finset (Fin k → Fin B) := Finset.univ; let A := V.filter (fun v => ∃ z : ℕ → ℕ, z 0 = y ∧ ∀ i : Fin k, let b := B * h i + (v i).val + 1; 2 ^ b * z i.val % 3 = 1 ∧ (i.val + 1 = k ∨ 2 ^ b * z i.val % 9 ≠ 1) ∧ z (i.val + 1) = (2 ^ b * z i.val - 1) / 3); ∀ J : Finset (Fin k), (∀ i ∈ J, 0 < i.val) → (∀ a : ℕ, ∃ j : ℕ, a ≤ j ∧ j ≤ a + L ∧ ∀ i ∈ J, i.val ≠ j) → ∀ u : Fin k → Fin B, (A.filter (fun v => ∀ i ∈ J, v i = u i)).card * B ^ J.card = A.card)))
~~~

</details>

## inverse-offset-comparison

**固定块号后逆间距偏移和的分布函数比较**　数学推导　[L-collatz-inverse-offset-comparison](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-inverse-offset-comparison)

从正整数 y 出发，3∤y。逆读 k 次，每次用正间距 b 将 z 换成 (2ᵇz−1)/3，须为整数，除最后一次外仍须不被 3 整除。固定任意非负整数 hᵢ，写 bᵢ=54hᵢ+vᵢ，1≤vᵢ≤54。比较两个等权样本，一组取全部合法偏移向量，另一组取全部 54ᵏ 个偏移向量，均无总长限制。证明当 k 趋于无穷时，两组中偏移和不超过 m 的比例之差趋于 0，对一切 y、块号向量和非负整数 m 一致。

<details><summary>English statement and starting points</summary>

Start at a positive integer y not divisible by 3. At each of k reverse steps a positive gap b sends z to (2ᵇz−1)/3, required to be integral and, except at the last update, not divisible by 3. Fix arbitrary nonnegative integers hᵢ and write bᵢ=54hᵢ+vᵢ with 1≤vᵢ≤54. Compare the uniform sample of legal offset vectors and the uniform sample of all 54ᵏ vectors, neither with a total length cap. Prove that as k tends to infinity the difference of the two proportions with offset sum at most m tends to zero uniformly in y, the block vector and every integer m≥0.

The units modulo 81 recover conditional two-coordinate laws after an unobserved step. Delete the first position and periodically spaced separators, then compute conditional means and variances of the remaining stretches given the earlier history. Replace stretches from right to left using a third order remainder bound for smooth tests. Use the largest atom in the independent sample to pass to distribution functions. Prove uniformity or give a sequence of block vectors with persistent discrepancy. The comparison feeds endpoint counts. Matching variances alone does not handle a length cutoff.

</details>

**如何着手**　模 81 的单位表可在一次未指定的选择后恢复两位偏移的条件联合分布。先从首位开始每隔若干位删掉一个位置，对剩余各段核算给定更早历史时的条件均值和方差。再由末段向前逐段替换，对平滑函数控制三阶余项，用独立样本的点质量上界回到分布函数。须有统一误差，若能找到偏差不消失的块号序列即可推翻。比较结果供逐末点计数使用，只有方差相近仍不足以处理总长切口。

**纸面推导**

以 $\mu=55/2$、$\sigma^2=(54^2-1)/12$ 记单个均匀偏移的均值、方差。合法样本中，首位以外任意两位都独立均匀。更精确地，取一段连续位置，空出紧邻段前的一步，条件于此空位以前的所有选择。段内任意一位和任意两位仍有相同的均匀律。若所选位置从段中途开始，先固定直至其前两位的历史，再用前一题的空位论证，最后平均。这个条件版本允许按段计算方差。

例如 $k\ge2$ 时，若第一步在 1 至 6 内的可选余类是 $r<s$，则 $v_0$ 是等概率取 $r,s$ 再加独立的 $6U$，其中 $U$ 均匀取 0 至 8。首位对 $j\ge2$ 的 $v_j$ 独立，由 $j-1$ 位刷新即可。因此总和均值为 $24+(r+s)/2+(k-1)\mu$，方差为 $240+(s-r)^2/4+(k-1)\sigma^2+2\operatorname{Cov}(v_0,v_1)$。首对不能直接套用空位论证。

以下统一把各坐标减 $\mu$，把总和除以 $\sqrt{k}$。取 $d=\lfloor k^{1/8}\rfloor$，删去位置 $0,d+1,2(d+1),\ldots$，余下各段至多 $d$ 位。两种样本删去部分的归一化和的绝对一阶矩都是 $O(d^{-1/2}+k^{-1/2})$，因为首位有界，其余被删位置两两独立、中心化，方差可加。对固定的有界光滑检验函数 $f$，若其一阶和三阶导数有界，删除代价由一阶导数界控制，对所有平移一致。

从最后一段往前，把每段换成独立的均匀偏移，已换部分与原样本独立。给定当前段前空位以前的全部历史和已换部分，归一化段和的条件均值为零、条件二阶矩为段长乘 $\sigma^2/k$，与替换后相同。两边绝对值至多 $27d/\sqrt k$。在其余项之和处把 $f$ 展到二阶，前两阶矩完全抵消，总余项至多
$$O\bigl(\|f^{(3)}\|_\infty(1+k/d)d^3 k^{-3/2}\bigr)=o(1).$$
故两样本的归一化总和对这些检验函数的期望差一致趋零。

独立样本每位可写成 $1+2U'+D$，其中 $U'$ 均匀取 0 至 26，$D$ 是独立公平比特。固定各 $U'$ 后，未归一化总和最大点质量为 $2^{-k}\binom{k}{\lfloor k/2\rfloor}=O(k^{-1/2})$。偶数 $k=2j$ 时写成 $\prod_{i=1}^j(1-1/(2i))\le(j+1)^{-1/2}$，奇数时再卷积一个比特不会提高最大值。因此归一化后长度 $\delta$ 的区间质量为 $O(\delta+k^{-1/2})$。在任意半直线切口两边，用宽 $\delta$ 的平滑过渡从上下夹住其示性函数，可把 $u^3(1-u)^3$ 在 $[0,1]$ 归一积分作过渡。先固定 $\delta$ 令 $k$ 趋于无穷，再令 $\delta$ 趋零，即得所有阈值的一致结论。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k y : ℕ, K ≤ k → 0 < k → y % 3 ≠ 0 → ∀ h : Fin k → ℕ, let B : ℕ := 54; let V : Finset (Fin k → Fin B) := Finset.univ; let A := V.filter (fun v => ∃ z : ℕ → ℕ, z 0 = y ∧ ∀ i : Fin k, let b := B * h i + (v i).val + 1; 2 ^ b * z i.val % 3 = 1 ∧ (i.val + 1 = k ∨ 2 ^ b * z i.val % 9 ≠ 1) ∧ z (i.val + 1) = (2 ^ b * z i.val - 1) / 3); ∀ m : ℕ, let F : Finset (Fin k → Fin B) → ℝ := fun S => ((S.filter (fun v => (∑ i : Fin k, ((v i).val + 1)) ≤ m)).card : ℝ) / (S.card : ℝ); |F A - F V| ≤ ε)
~~~

</details>

## 附录　由偏移和比较得到的独立推论

若只使用块号条件分布，在 $k^3≤Cn^2$ 时也能推出 $q_kN_n(y)/\binom nk$ 对合格末点一致趋于 1，其中 $C$ 是任意固定正常数。这里说明 inverse-offset-comparison 怎样处理总间距切口附近的正比例误差带。若需要更大深度或首项，前文的混合差分法给出更强结论。

证明对任意正单位 $z$ 的 $G(k,n,z)$ 都成立。取任意趋向无穷的 $n$ 和合格参数。若 $k$ 有界，秩标签的二项式上下界即给结论。若一致性失效，可取误差有固定下界且 $k\to\infty$ 的子列，以下只需排除这种情形。

记 $P=\binom nk$，$Q=q_kG(k,n,z)$。在 $b_i=54h_i+v_i$ 的每个固定 $h$ 下，先不加总长限制，普通向量和带权合法向量的总重都是 $54^k$。限长后分别乘上两种偏移和 $V$ 不超过 $n-54H$ 的概率，$H=\sum h_i$。置
$$\mu=55/2,\quad d=\lceil\sqrt k\rceil,\quad s=\lfloor(n-\mu k)/54\rfloor,\quad B(u)=\binom{u+k}k\ (u\ge0),$$
负下标取零，$B(u)$ 就是 $H\le u$ 的块向量数。用 $B_*=54^kB(s)$ 归一。因 $k=o(n)$ 且 $k^{3/2}\le\sqrt C n$，充分大时 $s\ge n/108$，$kd/(s+1)\le R=216\sqrt C$。故任意整数 $j\ge0$ 有 $B(s+jd)\le B(s)e^{Rj}$，逐因子用 $1+a\le e^a$ 即得。

两种样本都有一致的高斯尾。去掉首位，在奇下标、偶下标中分别独立均匀，由连续段判据可知。中心化偏移绝对值至多 27，均匀者对称，指数矩至多 $\cosh(27t)\le e^{27^2t^2/2}$。对两组用柯西不等式，加回首位得到
$$\mathbb E e^{t(V-\mu k)}\le e^{27|t|+27^2kt^2}.$$
当 $j\ge1$，取 $|t|=j/(54\sqrt k)$，每一侧超过或达到 $54jd$ 的概率至多 $e^{-j^2/4}$。

固定 $J\ge1$。对 $H\le s-Jd$，两种样本的损失概率都至多 $e^{-J^2/4}$。对 $s+jd<H\le s+(j+1)d$，$j\ge J$，成功概率都至多 $e^{-j^2/4}$，因为 $H$ 整数吸收了取整误差。对剩余中间段，inverse-offset-comparison 给出每张表的概率差至多 $\delta_k\to0$，阈值为负时两边同为零。于是
$$|Q-P|/B_*\le 2e^{-J^2/4}+e^{RJ}\delta_k+2\sum_{j\ge J}e^{R(j+1)-j^2/4}.$$
先令 $k$ 趋于无穷，再令 $J$ 趋于无穷，得右侧可任意小。

普通向量在 $H\le s-d$ 时成功概率至少 $1-e^{-1/4}$。充分大时 $d\le s/2$，逐因子有 $B(s)/B(s-d)\le\exp(kd/(s-d+1))\le e^{2R}$。故 $P/B_*\ge(1-e^{-1/4})e^{-2R}>0$。相除得到所求。取 $z=y$ 用逆读双射回到原文的 $N_n(y)$。
