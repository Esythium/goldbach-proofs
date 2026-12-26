# 两名访客能否在同一天相遇

[全辑索引](../README.md) · [从相邻起点到全体有序对](basin_plus.md) · [同日相遇的有限覆盖与移动目标](basin_extra.md)

本页列出数学题面和研究提示。折叠的 Lean 部分是需要证明的命题类型。条件定理只证明显式前提下的结论。

- [首达双时钟在两倍和三倍前缀的平移](#basin-clock-dilation)　数学推导
- [两名访客的同日相遇率读出终圈周期](#basin-pair-limit)　条件定理
- [统一访客相遇率与有界周期点及全体最终周期](#basin-pair-criterion)　条件等价定理
- [两名访客同日同奇步数相遇的比例趋零](#basin-strong-pairs)　条件定理

快捷映射 $T$ 对偶数减半，对奇数 $x$ 取 $(3x+1)/2$。每步以前的状态叫输入。设 $q_h(x)$ 是前 $h$ 个输入中的奇数个数。所有起点和目标都是正整数。对访问 $t$ 的起点 $x$，首达记录为 $(u,a)$，其中 $u=\min\{j\ge0:T^jx=t\}$，$a=q_u(x)$。目标自身记录为 $(0,0)$。若 $t$ 为奇数，普通映射的首次命中天数为 $u+a$。偶目标被普通时钟额外访问的情形不在这个换算内。

令 $F=F(t,X)$ 为 $[1,X]$ 中不同访客数，$A(t,X,m,r,s)$ 为上述记录模 $m$ 等于 $(r,s)$ 的人数。所有配对均有序且计对角线。$E$ 数存在 $k\ge0$ 满足 $T^k x=T^k y$ 的访客对。$G$ 还要求该时刻 $q_k(x)=q_k(y)$。$p$ 为从 $t$ 开始最小的正重复时差，无重复取零。若 $p>0$，$w$ 记该终圈一周中的奇输入数。奇单位指不被 3 整除的正奇数。

## 输入与适用范围

[整段同步的三次对数估计](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/05188fde2b8b58a28586ae8ee7c94ed7e1f78602/lean/Conjectures/Collatz/BasinAnchor/Cubic.lean#L57) 对模 $2^h$ 的全部代表，给出长度 2 的强同步失败比例 $O(1/\sqrt h)$。这里强同步同时比较末点和前 $h$ 个奇输入计数。平移 $v2^h$ 后，时刻 $j\le h$ 的增量是 $v2^{h-j}3^{q_j(x)}$，因为 $j<h$ 时该增量为偶数，可逐步归纳。因此一对输入同步且奇步数相同的性质按锚点模 $2^h$ 周期重复，代表跨过余类边界时也成立。取整周期和一个余段，得 $V(h,Y)\ll Y/\sqrt h+2^h$。按精度先选 $h$ 再取充分大 $Y$，即得联合均分命题所需的前提。

[固定目标正下密度](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a2d42745af38634255231671521f2cec9a9661ce/lean/Conjectures/Collatz/BasinUnitDensity.lean#L14) 是社区已有的无附加数学假设的声明和证明，给出每个固定奇单位的 $F\ge c_t X$，常数和起效点均可依赖 $t$。两项输入此处按公开源码使用，没有重新编译或审查整条依赖链。下文为纸面推导，各题是否以某项输入作前提见题面。

若 $3\mid t$，任何进入 $t$ 的轨迹只能用偶步，因为奇步之后永远不被 3 整除。访客恰为 $2^j t$，奇输入数恒零。绝对误差 $o(X)$ 容许这种情况，不能推出相对均分。若 $3\nmid t$ 且 $t$ 偶，可取 $e\in[1,6]$ 使 $2^et\equiv4\bmod9$，则奇单位 $(2^e t-1)/3$ 在 $e$ 步后访问 $t$，其全部访客也访问 $t$。

固定 $t$ 时，所有 $2^jt$ 都首次在第 $j$ 步到达 $t$，所以访客集永远无限。对 $3\mid t$，$X\ge t$ 时恰有 $F=1+\lfloor\log_2(X/t)\rfloor$，日期依次为 $0,\ldots,F-1$。若 $p>0$，按日期模 $p$ 分组的人数相差至多 1，故同日相遇率仍趋于 $1/p$。若 $p=0$，只有自身能相遇，比例为 $1/F$。强同步在两种情况下都只计自身，因为首达前奇输入数全为零，而任何正周期必含奇步。这里用的是直接枚举和后文的相遇判定，并未由 $o(X)$ 除以稀疏的 $F$。若目标随前缀移动至 $t=X$，至少对 $3\mid X$ 有 $F=1$，两率都为 1。若 $X<t$ 甚至可能没有访客，只有绝对计数式可直接使用。

## 先看一个分界

目标 1 的最小周期为 2，周期向量为 $(2,1)$。以起点 1 和 4 为例，两者首达记录分别是 $(0,0)$ 和 $(2,0)$。它们在第 2 步同为 1，此前奇输入数不同，之后的差也一直存在。在本篇列出的输入下，basin-pair-limit 和 basin-strong-pairs 给出全部访客对中的两个极限，分别为 $1/2$ 与 0。

## basin-clock-dilation

**首达双时钟在两倍和三倍前缀的平移**　数学推导　[L-collatz-basin-clock-dilation](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-basin-clock-dilation)

快捷映射 T 偶数减半，奇数 n 取 (3n+1)/2。固定正整数 t,m。A(X,r,s) 数 [1,X] 中首次到 t 的步数和此前奇输入数模 m 分别等于 r,s 的起点，允许零步，未到者不计。V(h,Y) 数 1≤n≤Y 中 n 与 n+1 在第 h 步末值或此前奇输入数不同的 n。对任意非负整数 X,h,r,s，置 B=t·2ʰ+V(h,2X)，证明 |A(2X,r+1,s)−2A(X,r,s)|≤B 且 |A(3X,r,s)−3A(X,r,s+1)|≤3B+V(h,3X)。

<details><summary>English statement and starting points</summary>

Use the shortcut map T that halves evens and sends odd n to (3n+1)/2. Fix positive integers t,m. Let A(X,r,s) count starts in [1,X] whose first visit to t takes r steps with s odd inputs, both counts taken modulo m. Include time zero and exclude nonvisitors. Let V(h,Y) count 1≤n≤Y for which n and n+1 differ in endpoint or odd input count after h steps. For nonnegative integers X,h,r,s set B=t·2ʰ+V(h,2X). Prove |A(2X,r+1,s)−2A(X,r,s)|≤B and |A(3X,r,s)−3A(X,r,s+1)|≤3B+V(h,3X).

Existing block estimates retain both endpoint and odd input count. Start by comparing 2n with 2n−1 and using 3n−1 as the center of a triple. Charge starts reaching t before synchronization separately, since their first visits can be lost. The two finite inequalities, including empty prefixes, zero steps and every modulus, supply the shifts for joint clock equidistribution. Endpoint equality alone leaves the second coordinate uncontrolled.

</details>

**如何着手**　整段同步的已有估计同时保留终点和奇步数。这里要把有限同步换成首达记录之间的精确平移，先把 2n 与 2n−1 比较，再把 3n−1 作为三元组的中心。若起点已在同步以前经过 t，首达标签可能丢失，须单列这批起点。交付应覆盖空前缀、零步和全部模数。这两式用于推出双时钟均分。只做末点相同的版本无法校正第二个坐标。

**纸面推导**

记首达二元组模 $m$ 为 $\lambda(x)$，未到记作空，平移保持空。置 $u=t2^h$。若 $x>u$，由 $x\le 2^j T^j x$，前 $h$ 步连同起点都不可能到达 $t$。于是两个都超过此界且在 $h$ 步同终点、同奇步数的起点标签相同，含都未到的情形。

依次取 $1\le n\le X$。先去掉 $2n-1\le u$ 的早期行，以及 $2n-1,2n$ 强同步失败的行。去掉的行数至多 $B$。在保留行，$\lambda(2n)=\lambda(n)+(1,0)=\lambda(2n-1)$。在去掉的行，除 $2n=t$ 外，偶项仍严格按规则平移，故每行误差至多 1。若 $t$ 为偶数，$u$ 偶，早期行数至多 $u/2$，每行至多损失 2，合计至多 $u$。若 $t$ 为奇数，偶项恒按规则平移，早期各行最多损失 1。非早期同步失败只可能损失奇项。由此得第一式。

保留行另有 $T(2n-1)=3n-1$，故 $\lambda(3n-1)=\lambda(n)+(0,-1)$。考虑三元组 $3n-2,3n-1,3n$，最小值至少 $2n-1$。保留行中两条内部相邻边每失败一次至多损失该侧一个标签，各边跨行不重复，总数至多 $V(h,3X)$。去掉的每行最多损失三项。比较原标签 $(r,s+1)$ 即得第二式。空前缀时两式左边均为零。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let q : ℕ → ℕ → ℕ := fun h x => ∑ i ∈ Finset.range h, (Tn i x % 2); let V : ℕ → ℕ → ℕ := fun h X => cnt X (fun i => Tn h (i + 1) ≠ Tn h (i + 2) ∨ q h (i + 1) ≠ q h (i + 2)); let fstHit : ℕ → ℕ → ℕ → Prop := fun x t k => Tn k x = t ∧ ∀ j : ℕ, j < k → Tn j x ≠ t; let A : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := fun t X m r s => cnt X (fun i => ∃ k : ℕ, fstHit (i + 1) t k ∧ k % m = r % m ∧ q k (i + 1) % m = s % m); ∀ t X h m r s : ℕ, 0 < t → 0 < m → |(A t (2 * X) m (r + 1) s : ℝ) - 2 * (A t X m r s : ℝ)| ≤ (t : ℝ) * 2 ^ h + V h (2 * X) ∧ |(A t (3 * X) m r s : ℝ) - 3 * (A t X m r (s + 1) : ℝ)| ≤ 3 * ((t : ℝ) * 2 ^ h + V h (2 * X)) + V h (3 * X))
~~~

</details>

## basin-pair-limit

**两名访客的同日相遇率读出终圈周期**　条件定理　[L-collatz-basin-pair-limit](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-basin-pair-limit)

快捷 T 偶数减半、奇数 n 取 (3n+1)/2。F 数 [1,X] 访问正目标 t 的起点，A 数其中首达步数和此前奇输入数模 m 为 r,s 的起点，允许零步。假设任给正整数 m 和 ε&gt;0，有 K 使所有 X≥Kt、t&gt;0、非负 r,s 均满足 |m²A−F|≤εX。固定 t 若 F≥cX 对某 c&gt;0 及充分大 X 成立，令 p 为 t 轨道发生重复的最小正时差，无重复取 0。证明访客有序对中同一步相遇的比例趋于 p 的倒数，p=0 时趋零。计入对角线。

<details><summary>English statement and starting points</summary>

The shortcut T halves evens and sends odd n to (3n+1)/2. In [1,X] let F count visitors to positive t and A those with first hitting time and prior odd input count congruent to r,s modulo m, allowing time zero. Assume each positive integer m and ε&gt;0 admit K with |m²A−F|≤εX for every X≥Kt, positive t and nonnegative r,s. Fix t with F≥cX eventually for some c&gt;0. Let p be the least positive gap between equal states of the trajectory from t, or zero if none. Prove that the fraction of ordered visitor pairs meeting at equal times tends to 1/p for p positive and to zero otherwise. Include diagonal pairs.

Move every meeting beyond both first visits. Check whether their time difference produces a repeat on the future of t. Use the assumed residue law to sum squared phase masses. With no repeat, use an arbitrary fixed modulus as an upper bound before increasing it. A community proof supplies positive lower density for fixed odd targets coprime to three. Both branches are needed for the uniform collision criterion. The trivial cycle alone checks normalization.

</details>

**如何着手**　先把相遇时刻推迟到两次首达之后。若两条轨道都经过 t，比较首达时差是否能在 t 的后续轨道上产生重合。用首达方格均分假设计算周期情形各相位的平方和。无重复时先取任意固定模数做上界，再放宽模数。固定奇单位目标的正下密度有社区证明。须提交包含未入圈分支的完整蕴含，单验平凡圈只能校对归一化。此式用来判断统一正比例能否约束全部终圈。

**纸面推导**

固定 $t$，按第一坐标模 $m$ 计数 $N_r=\sum_{s<m}A(t,X,m,r,s)$。由假设 $N_r=F/m+o(X)$，再由 $F\ge cX$ 得 $N_r/F\to 1/m$。这一步无须 $F/X$ 有极限。

设两次首达步数为 $u\le v$。若同日相遇，延迟到 $k\ge v$ 仍相遇，此时 $T^{k-v}t=T^{k-v+v-u}t$。反向有这样的重复便可取 $k$ 为 $v$ 加上较早的重复位置。无重复时只能 $u=v$，因此 $E/F^2\le\sum_{r<m}(N_r/F)^2\to1/m$ 对每个固定 $m$ 成立，放大 $m$ 即得零。

若 $p>0$，存在某日起的 $p$ 周期尾。任何重复时差 $d>0$ 都在足够晚的日期仍给重复，把 $d$ 除以 $p$，余数若正则给更小时差，矛盾。反之每个 $p$ 的倍数都可用。故相遇恰等价于 $u\equiv v\bmod p$，取 $m=p$ 得精确平方和，极限 $1/p$。这包含 $t$ 自身在圈外的情况。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let q : ℕ → ℕ → ℕ := fun h x => ∑ i ∈ Finset.range h, (Tn i x % 2); let fstHit : ℕ → ℕ → ℕ → Prop := fun x t k => Tn k x = t ∧ ∀ j : ℕ, j < k → Tn j x ≠ t; let A : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := fun t X m r s => cnt X (fun i => ∃ k : ℕ, fstHit (i + 1) t k ∧ k % m = r % m ∧ q k (i + 1) % m = s % m); let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let F : ℕ → ℕ → ℝ := fun t X => (cnt X (fun i => R (i + 1) t) : ℝ); let E : ℕ → ℕ → ℝ := fun t X => ∑ i ∈ Finset.range X, (cnt X (fun j => R (i + 1) t ∧ R (j + 1) t ∧ ∃ k : ℕ, Tn k (i + 1) = Tn k (j + 1)) : ℝ); let ret : ℕ → ℕ → Prop := fun t p => 0 < p ∧ ∃ a : ℕ, Tn (a + p) t = Tn a t; let per : ℕ → ℕ → Prop := fun t p => (p = 0 ∧ ∀ d : ℕ, ¬ ret t d) ∨ (ret t p ∧ ∀ d : ℕ, d < p → ¬ ret t d); (∀ m : ℕ, 0 < m → ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ t X r s : ℕ, 0 < t → K * t ≤ X → |(m : ℝ) ^ 2 * (A t X m r s : ℝ) - F t X| ≤ ε * X) → ∀ t p : ℕ, 0 < t → per t p → (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → c * X ≤ F t X) → (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X → |E t X / (F t X) ^ 2 - (if p = 0 then 0 else (1 : ℝ) / p)| ≤ ε))
~~~

</details>

## basin-pair-criterion

**统一访客相遇率与有界周期点及全体最终周期**　条件等价定理　[L-collatz-basin-pair-criterion](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-basin-pair-criterion)

快捷 T 偶数减半、奇数 n 取 (3n+1)/2。对每个不被 3 整除的正奇数 t，F 数 [1,X] 内访问 t 的起点，E 数两者均访问 t 且同一步相遇的有序对，计零步与对角线。假设 E/F² 趋于 t 轨道最小正重复时差的倒数，无重复时趋零。证明下列条件等价。存在统一 c&gt;0，使每个这样的 t 都在任意大的某些 X≥t 上有 E≥cF²。每条正轨道都重复，且所有正周期点有共同上界。

<details><summary>English statement and starting points</summary>

The shortcut T halves evens and sends odd n to (3n+1)/2. For every positive odd t coprime to three, F counts visitors in [1,X] and E counts ordered pairs of visitors meeting at equal times, including time zero and diagonal pairs. Assume E/F² tends to the reciprocal of the least positive repeat gap from t, or zero for no repeat. Prove equivalence between a uniform c&gt;0 with E≥cF² for each such t at arbitrarily large X≥t and the conjunction of eventual repetition for every positive start and boundedness of all positive periodic points.

Use the collision limit to bound least repeat gaps. Show that every positive orbit reaches an odd integer coprime to three. To bound periodic points, expand one affine period or use the existing height estimate. Conversely choose one constant for all targets while allowing target dependent cutoffs. Prove both directions. One target gives no global bound, and eventual periodicity leaves the number of terminal cycles undecided.

</details>

**如何着手**　用访客相遇率极限先把统一下界换成最小重复时差上界。任一正整数总能沿轨道到达奇单位。要从周期长度约束每个周期点，可展开一周的仿射公式，或对接已有的周期点高度界。反向要说明同一个常数覆盖所有指定目标，截断起点可以依赖目标。交付双向证明，划清最终周期与到达 1 的区别。只做一个目标不能完成全局周期点有界的归约。

**纸面推导**

若下界成立，$X\ge t$ 时 $F\ge1$，故逐个固定目标均有正的极限且至少为 $c$。因而其轨道均重复，最小正时差 $p\le1/c$。任意正整数先除尽 2，再走一次奇步，结果模 3 为 2，继续除尽 2 得到允许的目标。因此任一正轨道都重复。

取正周期点 $x$。同一圈上的目标 $t$ 的最小重复时差就是 $x$ 的最小周期。确实，周期点轨道上任意重复均可推迟至原周期的倍数，给出 $x$ 的正返回，反向将返回推迟至 $t$ 即可。令 $L=\lceil1/c\rceil$。写 $2^j T^j x=3^{q_j}x+b_j$，$b_0=0$，偶步 $b$ 不变，奇步 $b_{j+1}=3b_j+2^j$，归纳给 $b_j\le4^j$。一周必含奇步，否则正整数无法返回。于是 $(2^p-3^{q_p})x=b_p>0$，系数为正整数，故 $x\le4^L$。

反向设所有正周期点至多为 $M$，每条轨道终入圈。最小周期内各点互异，故 $1\le p\le M$。取 $c=1/(2(M+1))$，各目标极限均严格大于 $c$，在各自充分大的前缀即达标。此处没有得到唯一周期。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let F : ℕ → ℕ → ℝ := fun t X => (cnt X (fun i => R (i + 1) t) : ℝ); let E : ℕ → ℕ → ℝ := fun t X => ∑ i ∈ Finset.range X, (cnt X (fun j => R (i + 1) t ∧ R (j + 1) t ∧ ∃ k : ℕ, Tn k (i + 1) = Tn k (j + 1)) : ℝ); let ret : ℕ → ℕ → Prop := fun t p => 0 < p ∧ ∃ a : ℕ, Tn (a + p) t = Tn a t; let per : ℕ → ℕ → Prop := fun t p => (p = 0 ∧ ∀ d : ℕ, ¬ ret t d) ∨ (ret t p ∧ ∀ d : ℕ, d < p → ¬ ret t d); let good : ℕ → Prop := fun t => 0 < t ∧ t % 2 = 1 ∧ t % 3 ≠ 0; (∀ t p : ℕ, good t → per t p → (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X → |E t X / (F t X) ^ 2 - (if p = 0 then 0 else (1 : ℝ) / p)| ≤ ε)) → ((∃ c : ℝ, 0 < c ∧ ∀ t : ℕ, good t → ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧ t ≤ X ∧ c * (F t X) ^ 2 ≤ E t X) ↔ ((∀ x : ℕ, 0 < x → ∃ i j : ℕ, i < j ∧ Tn i x = Tn j x) ∧ (∃ M : ℕ, ∀ x k : ℕ, x ≥ 1 → k > 0 → Tn k x = x → x ≤ M))))
~~~

</details>

## basin-strong-pairs

**两名访客同日同奇步数相遇的比例趋零**　条件定理　[L-collatz-basin-strong-pairs](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-basin-strong-pairs)

快捷 T 偶数减半、奇数 n 取 (3n+1)/2。F 数 [1,X] 中访问正目标 t 的起点，A 数其中首达步数和此前奇输入数模 m 为 r,s 的起点，计零步。假设每给正整数 m 与 ε&gt;0，有 K 使所有 X≥Kt、t&gt;0、非负 r,s 满足 |m²A−F|≤εX。固定 t 若 F≥cX 对某 c&gt;0 及充分大 X 成立，证明有序访客对中能在某一共同步数取相同末值且此前奇输入数也相同的比例趋零，计入对角线。

<details><summary>English statement and starting points</summary>

The shortcut T halves evens and sends odd n to (3n+1)/2. In [1,X] let F count visitors to positive t and A those with first hitting time and prior odd input count congruent to r,s modulo m, allowing time zero. Assume each positive integer m and ε&gt;0 admit K with |m²A−F|≤εX for all X≥Kt, t positive and r,s nonnegative. Fix t with F≥cX eventually for some c&gt;0. Prove that the fraction of ordered visitor pairs meeting after the same number of steps with equal odd input counts up to that time tends to zero. Include diagonal pairs.

Block synchronization controls neighboring starts. Test whether it can supply arbitrary visitor pairs by extending a meeting into the periodic tail and examining the subgroup generated by the two counts in one period. Treat the absence of a periodic tail separately. Proving the limit rules out using strong synchronization alone for the uniform pair bound. The question for equal endpoints without the extra count remains open.

</details>

**如何着手**　已有整段同步定理保证相邻起点很容易同日同奇步数相遇。本题检查任意两个访客能否照搬这种观察。先把相遇延长到两条轨道都在目标的周期尾上，再看首达二元组之差是否属于整周步数向量生成的子群。无周期尾时要另证两份首达记录相同。交付完整极限将排除用强同步证明统一配对下界的办法，保留只要求末值相同的开放问题。

**纸面推导**

两条轨道若同日同奇步数相遇，此后这两项相等永久保持。设首达记录为 $(u,a),(v,b)$，其中 $u\le v$。若目标轨道不重复，由同日相遇得 $u=v$，再由奇步数相同得 $a=b$。若目标终入最小周期 $p$ 的圈，记一周奇输入数为 $w$。把相遇推迟到充分晚的 $k$。有 $v-u=jp$，且两条轨道在目标之后多走的这 $jp$ 步位于周期尾的末段，故 $b-a=jw$。于是两份记录之差在模 $m$ 下属于 $(p,w)$ 生成的子群，至多 $m$ 种。

固定第一名访客，允许的第二名至多分布在 $m$ 格内。每格人数由两项假设至多 $F/m^2+o(F)$。于是 $G/F^2\le1/m+o(1)$。先取 $X$ 上极限再让 $m$ 增大即得结论。仅有两坐标各自均分时，不能断言任一斜线质量小。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let q : ℕ → ℕ → ℕ := fun h x => ∑ i ∈ Finset.range h, (Tn i x % 2); let fstHit : ℕ → ℕ → ℕ → Prop := fun x t k => Tn k x = t ∧ ∀ j : ℕ, j < k → Tn j x ≠ t; let A : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := fun t X m r s => cnt X (fun i => ∃ k : ℕ, fstHit (i + 1) t k ∧ k % m = r % m ∧ q k (i + 1) % m = s % m); let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let F : ℕ → ℕ → ℝ := fun t X => (cnt X (fun i => R (i + 1) t) : ℝ); let G : ℕ → ℕ → ℝ := fun t X => ∑ i ∈ Finset.range X, (cnt X (fun j => R (i + 1) t ∧ R (j + 1) t ∧ ∃ k : ℕ, Tn k (i + 1) = Tn k (j + 1) ∧ q k (i + 1) = q k (j + 1)) : ℝ); (∀ m : ℕ, 0 < m → ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ t X r s : ℕ, 0 < t → K * t ≤ X → |(m : ℝ) ^ 2 * (A t X m r s : ℝ) - F t X| ≤ ε * X) → ∀ t : ℕ, 0 < t → (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → c * X ≤ F t X) → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X → G t X ≤ ε * (F t X) ^ 2)
~~~

</details>
