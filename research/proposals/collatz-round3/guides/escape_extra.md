# 高位会合的时钟误差

[全辑索引](../README.md) · [同一高度带两次访问之间能隔多久](escape.md) · [简单段的两个方向与异步会合](escape_plus.md)

本页列出数学题面和研究提示。折叠的 Lean 部分是需要证明的命题类型。条件定理只证明显式前提下的结论。

- [高位相遇的双侧误差按最低点的二十分之一次幂衰减](#escape-high-error)　数学推导

两支各自没有重复，允许提前会合，也允许其中一支只取共同末点。把每个奇输入的对数校正按高度加总，误差由两支各自的最低点控制。旧界（escape-fork-error）中的 $300h^{-1/40}$ 可直接由这里的 $180h^{-1/20}$ 放宽得到，另一支同理。

## escape-high-error

**高位相遇的双侧误差按最低点的二十分之一次幂衰减**　数学推导　[L-collatz-escape-high-error](https://www.goldbach.tech/problems/collatz/?lang=zh&lemma=L-collatz-escape-high-error)

正整数上的 T 在偶数处取半，把奇数 y 送到 (3y+1)/2。从正整数 x,y 分别走 i,j 步到同一末点，步数是非负整数。假设每条轨道从起点至该末点各自全程互异，分别有正整数下界 h,k。令 a,b 为两段的奇输入数，ln 为自然对数。证明 (i−j)ln 2−(a−b)ln 3−ln(x/y) 位于闭区间 [−180/k^(1/20),180/h^(1/20)]。两条轨道可以提前相遇。

<details><summary>English statement and starting points</summary>

On positive integers T halves even inputs and sends odd y to (3y+1)/2. Start at positive integers x,y and reach the same endpoint in i,j steps respectively, with i,j nonnegative integers. Each path including both endpoints has distinct terms and positive integer lower bounds h,k apply to the two paths respectively. Let a,b count their odd inputs and let ln be the natural logarithm. Prove that (i−j)ln 2−(a−b)ln 3−ln(x/y) belongs to the closed interval [−180/k^(1/20),180/h^(1/20)]. Earlier intersections are allowed.

On each simple path count states at most 2ⁿ. Put aside its last n terms. For each remaining state look n steps ahead. Weight words having too many odd inputs by powers of 12/7 and send the other states to distinct endpoints one layer down. Sum reciprocal contributions and use the logarithmic product identity. Both errors must use the respective floors with the displayed constant and no dependence on the lengths. This gives a uniform constraint on the two clocks at a high meeting.

</details>

**如何着手**　任意一条简单段中，按不超过 2ⁿ 统计点数。把最后 n 项单列，对其余点走 n 步。若奇输入太多就以 (12/7) 的幂给奇偶字加权，否则用各异的末值降到前一层。逐层累加倒数并代回对数乘积。需要对两段各自的最低点给出题设常数，不能引入依赖段长的余项。这把高位会合化为两个整数时钟之间的一致约束。

**纸面推导**

对一支简单段，令 $P_n$ 数其中不超过 $2^n$ 的点，含末点。$P_0\le1$。对 $n\ge1$ 先丢掉不足 $n$ 步可走的至多 $n$ 项。其余被计点 $u$ 往后走 $n$ 步，设奇输入数为 $w$，末值为 $z$。归纳展开有 $2^nz\le3^w(u+2^n-1)$。若 $4\cdot3^w\le2^n$，则 $z\le2^{n-1}$，且这些末值在段内互异。否则由 $3^{147}<2^{233}$ 知 $w+2>147n/233$。同一奇偶字的起点同余模 $2^n$，因而本层每字至多出现一次。取 $\lambda=12/7$，所有二进字的总权 $\sum\lambda^w=(1+\lambda)^n$，故后一类至多 $\lambda^2 r^n$，其中
$$r=(19/7)(7/12)^{147/233},\qquad 9/5<r<2^{19/20}.$$
两个严格比较可同取 $4660$ 次幂检验。于是 $P_n\le P_{n-1}+n+3r^n$。因 $1+3r/(r-1)<8$，得 $P_n\le8r^n+n(n+1)/2$。

取 $2^N\le h<2^{N+1}$。按 $[2^n,2^{n+1})$ 分组，整段倒数和至多
$$\sum_{n\ge N}2^{-n}P_{n+1}\le(480+10)2^{-N/20}<539h^{-1/20}.$$
第一项用 $2^{-1/20}<29/30$，第二项提出 $2^{-N/20}$ 后用 $2^{-19/20}<13/25$ 和 $\sum_{n\ge0}\binom{n+2}2 t^n=(1-t)^{-3}$，最后用 $2^{1/20}<11/10$。若共用末值为 $z$，则
$$i\ln2-a\ln3+\ln(z/x)=\sum_{u\ \mathrm{odd}}\ln(1+1/(3u))$$
右端只取奇输入，非负且小于 $180h^{-1/20}$。另一支用 $k$ 作相同估计，相减时 $z$ 消去。零步为空和，提前相遇不影响各自的计数。

<details><summary>Lean 4 · 仅目标类型</summary>

~~~lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let S : ℕ → ℕ → Prop := fun x n => ∀ i j : ℕ, i < j → j ≤ n → T^[i] x ≠ T^[j] x; let W : ℕ → ℕ → ℕ := fun x n => ((Finset.range n).filter (fun i => T^[i] x % 2 = 1)).card; ∀ x y i j h k : ℕ, 0 < h → 0 < k → S x i → S y j → (∀ a : ℕ, a ≤ i → h ≤ T^[a] x) → (∀ b : ℕ, b ≤ j → k ≤ T^[b] y) → T^[i] x = T^[j] y → let E : ℝ := ((i : ℝ) - (j : ℝ)) * Real.log 2 - ((W x i : ℝ) - (W y j : ℝ)) * Real.log 3 - Real.log ((x : ℝ) / (y : ℝ)); -(180 / ((k : ℝ) ^ (1 / 20 : ℝ))) ≤ E ∧ E ≤ 180 / ((h : ℝ) ^ (1 / 20 : ℝ)))
~~~

</details>
