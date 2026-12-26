# 同一末点上的多条首达弧

[全辑索引](../README.md) · [由真实首达弧到周期点有界](bridge.md) · [开弧的错位、闭表的相位与重抽的代价](bridge_plus.md)

本页列出数学题面和研究提示。折叠的 Lean 部分是需要证明的命题类型。条件定理只证明显式前提下的结论。

- [同一末点上任意多条首达弧的正负错位与时钟逼近](#bridge-shared-signs)　数学推导

记录从奇入口 $x$ 首次降到指定的奇数 $h$。在到达后再走一步，得到 $V=(3h+1)/2$。错位 $J=(V-x)/2$ 说明还差多少才能闭合，时钟差 $D=K\ln3-(n+1)\ln2$ 则只读步数与奇数个数。先固定所需的时钟，再让同一个末点满足每条路的同余约束。

## bridge-shared-signs

**同一末点上任意多条首达弧的正负错位与时钟逼近**　数学推导　[L-collatz-bridge-shared-signs](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-bridge-shared-signs)

正整数上 T 偶时减半，奇时取 (3x+1)/2。给定 h≥3 且 h≡3 模 4。记录 (x,n) 要求 x 为奇数且 h&lt;x&lt;2h，n≥1，Tⁿx=h 且 Tʲx&gt;h 对所有 0≤j&lt;n 成立。记 K 为从 x 到 h 含两端的奇数个数，V=(3h+1)/2，J=(V−x)/2，D=K ln3−(n+1)ln2。任给正整数 d、非负整数 B、实数 ε&gt;0 和 d 个依次指定的正负号。证明可以固定整数 H&gt;B 和两列严格递增的正整数 Kᵢ、nᵢ，0≤i&lt;d，使每个 h=H+2^(B+2)·3^(K\_{d−1}−1)t（整数 t≥0）均满足上述 h 条件，并同时有 d 条入口互异的记录 (xᵢ,nᵢ)，奇数个数为 Kᵢ，xᵢ≡V 模 2ᴮ，|Jᵢ|&gt;B，0&lt;|Dᵢ|&lt;ε，Jᵢ 和 Dᵢ 均取第 i 个指定的符号。

<details><summary>English statement and starting points</summary>

On positive integers let T halve even x and send odd x to (3x+1)/2. For h≥3 congruent to 3 modulo 4, a record (x,n) consists of an odd h&lt;x&lt;2h and n≥1 with Tⁿx=h and Tʲx&gt;h for all 0≤j&lt;n. Let K count the odd entries from x through h, including both endpoints. Put V=(3h+1)/2, J=(V−x)/2 and D=K ln3−(n+1)ln2. Given integers d≥1 and B≥0, a real ε&gt;0 and any sequence of d signs, prove that one can fix an integer H&gt;B and two strictly increasing sequences of positive integers Kᵢ and nᵢ indexed by 0≤i&lt;d. For every integer t≥0 the value h=H+2^(B+2)·3^(K\_{d−1}−1)t must satisfy the stated conditions on h and admit d simultaneous records (xᵢ,nᵢ) with distinct starting points and odd counts Kᵢ. Require xᵢ≡V modulo 2ᴮ, |Jᵢ|&gt;B and 0&lt;|Dᵢ|&lt;ε, with both Jᵢ and Dᵢ having the prescribed sign at i.

A run of k odd steps and q halvings gives 3ᵏ(x+1)=2ᵏ(2ᑫh+1). Use an irrational rotation to choose the next odd count while keeping q in the exponent class required by the preceding power of 3. Check compatibility of the endpoint congruences before imposing a common height threshold. A proof must keep the same times and odd counts throughout the progression. A refutation must give parameters ruling out every such choice. Separate constructions at different endpoints do not suffice. This tests simultaneous near returns at one endpoint. It leaves open what happens after scaling the error by h or requiring one fixed offset.

</details>

**如何着手**　连续 k 次奇步再减半 q 次可用等式 3ᵏ(x+1)=2ᵏ(2ᑫh+1) 描述。先用无理旋转挑选下一个奇重，同时把 q 限在前一个三幂模数所要求的指数余类里。检查各条弧对 h 的要求相容，再一起取高度门槛。证明须在整条等差数列上沿用同一批步数和奇重，反驳须给定参数并排除所有这样的选择。分别造出不同末点的两条弧还不够。这个构造检验同一末点上多重近回返的局限，误差经 h 放大后的分离和固定错位的有界性仍需另行判断。

**纸面推导**

令 $\beta=\ln3/\ln2-1$。它为正且无理，否则会有正整数次的 3 幂等于 2 幂。取
$$0<\eta<\min\{\varepsilon/\ln2,\ \log_2(4/3)\}.$$

先证一个选参事实。给定正整数 $M$、任意整数 $r$ 和非空开区间 $I\subset(-\eta,\eta)$，存在任意大的正整数 $K$ 和相应的正整数 $q\equiv r\pmod M$，满足 $K\beta-q\in I$。为此看圆周上 $K\beta/M$ 的小数部分。给定任意小的 $\delta>0$，由抽屉原理对 $0,\beta/M,\ldots,N\beta/M$ 的小数部分分成 $N$ 个等长区间，取 $1/N<\delta$，可找到正整数 $l$ 使 $l\beta/M$ 与某个整数相差有符号的 $\gamma$，其中 $0<|\gamma|<\delta$。从任意下界 $K_0$ 出发，取 $K=K_0+jl$，$0\le j\le\lfloor1/|\gamma|\rfloor$，圆周上相邻采样点的最大空隙至多 $|\gamma|$。取 $\delta$ 小于 $(r+I)/M$ 的长度，就能进入该开区间的模 1 投影。这给出 $K\beta-r\in I+M\mathbb Z$，取 $K_0$ 足够大即有 $q>0$，也可使 $q$ 超过任意预定下界。

依次选 $K_i,q_i$，两列均严格递增。记 $k_i=K_i-1$，要求 $k_i\ge\max(1,B)$。把 $K_i\beta-q_i$ 限在指定符号一侧的 $(0,\eta)$ 或 $(-\eta,0)$ 中。第一项不加同余限制，以后再要求
$$q_i\equiv q_{i-1}\pmod {2\cdot3^{k_{i-1}-1}}.$$
以上每步都由选参事实实现。置 $n_i=k_i+q_i$，则 $D_i=(K_i\beta-q_i)\ln2$，符号和大小均已满足。特别地，时钟完全在选取 $h$ 之前固定。

对每个 $k\ge1$，有 $2^{2\cdot3^{k-1}}\equiv1\bmod 3^k$。基步为 $4\equiv1\bmod3$，归纳时将 $1+3^kv$ 立方即可。因而所有条件
$$2^{q_i}h\equiv-1\pmod {3^{k_i}}$$
逐级相容。最后一条等价于模 $3^{k_{d-1}}$ 的一个余类，向前逐条推出此前各条。再要 $h\equiv-1\bmod 2^{B+2}$，两个模互素，由中国剩余定理得到一个公差为 $2^{B+2}3^{k_{d-1}}$ 的等差数列。以下只需去掉这个数列的有限前缀。

固定其中一条记录的下标，暂略下标。置
$$u=(2^q h+1)/3^k,\qquad x=2^k u-1.$$
由同余知 $u$ 是正奇整数，$x$ 为奇数，且 $x\equiv-1\bmod 2^B$。因 $V+1=3(h+1)/2$，也有 $V\equiv-1\bmod 2^B$。当 $h$ 沿数列增大时，
$$\frac{x}{h}\longrightarrow \frac{2^{k+q}}{3^k}
   =\frac32\,2^{-(K\beta-q)}\in(1,2),\qquad
\frac{J}{h}\longrightarrow\frac34\left(1-2^{-(K\beta-q)}\right).$$
第一个极限落在 $(9/8,2)$，第二个极限非零且与 $D$ 同号。因此最终有 $h<x<2h$、$|J|>B$ 和指定符号。记录只有有限条，可取同一个足够大的首项 $H>\max(B,2)$，此后整条数列都满足这些要求。

最后逐步核验首达。从 $x$ 起前 $k$ 步的状态为 $3^j2^{k-j}u-1$，其中 $0\le j\le k$。前 $k$ 个输入均奇，依次严格升至 $3^ku-1=2^qh$。接下来的 $q$ 个输入均偶，最后一次减半才到 $h$，此前各值严格大于 $h$。从起点到末点正好 $k+1=K$ 个奇数。若两个入口相同，则到同一 $h$ 的首次命中时间也相同，违背 $n_i$ 严格递增。故所有入口互异。

本构造的各个 $J_i$ 绝对值都随 $h$ 增长。它没有产生固定错位的无界例族，也没有产生闭合记录。

**单项推论（bridge-matched-signs）。** 令 $d=1$，分别指定正号和负号，各取 $t=0$。这就在 $J>B$ 与 $J<-B$ 两侧分别给出 $h>B$、$x\equiv V\bmod 2^B$、$|D|<\varepsilon$ 的首达记录。若想两侧共用同一个末点，可直接令 $d=2$ 并依次指定两个符号。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let Arc : ℕ → ℕ → ℕ → Prop := fun h x n => h < x ∧ x < 2 * h ∧ x % 2 = 1 ∧ 0 < n ∧ X n x = h ∧ ∀ j < n, h < X j x; let W : ℕ → ℕ → ℕ := fun x n => ((Finset.range (n + 1)).filter (fun j => X j x % 2 = 1)).card; let D : ℕ → ℕ → ℝ := fun k n => (k : ℝ) * Real.log 3 - ((n : ℝ) + 1) * Real.log 2; ∀ (d B : ℕ) (ε : ℝ) (sign : ℕ → Bool), 0 < d → 0 < ε → ∃ (H : ℕ) (K n : ℕ → ℕ), B < H ∧ (∀ i < d, 0 < K i ∧ 0 < n i) ∧ (∀ i < d, ∀ j < d, i < j → K i < K j ∧ n i < n j) ∧ (∀ t : ℕ, let h := H + 2 ^ (B + 2) * 3 ^ (K (d - 1) - 1) * t; 3 ≤ h ∧ h % 4 = 3 ∧ ∃ x : ℕ → ℕ, (∀ i < d, ∀ j < d, i < j → x i ≠ x j) ∧ (∀ i < d, Arc h (x i) (n i) ∧ W (x i) (n i) = K i ∧ x i % (2 ^ B) = T h % (2 ^ B) ∧ |D (K i) (n i)| < ε ∧ (if sign i then 2 * x i + 4 * B < 3 * h + 1 ∧ 0 < D (K i) (n i) else 3 * h + 1 + 4 * B < 2 * x i ∧ D (K i) (n i) < 0))))
~~~

</details>
