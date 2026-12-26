# Collatz · cross

[补卷索引](../README.md) · [第三辑普通题](https://github.com/Esythium/goldbach-proofs/tree/d85e26421826c4ab355f571fb1e00c24cccb9165/research/proposals/collatz-round3)

## cross-cutoff

**挑战 · 开放** · `L-collatz-cross-cutoff`

### 双侧整数筛选后是否还会出现任意长的真轨道段

开放问题，真值未知。正整数上 T 把偶数减半，把奇数 x 送到 (3x+1)/2。对正整数 b，记 A(b) 为使 2ᵃ>3ᵇ 的最小自然数 a，J(b)=⌊b·3ᵇ/(2^A(b)−3ᵇ)⌋。令 K(n) 为 n<b≤2n 时 J(b) 的最大值。令 U(b)=⌊b·3ᵇ/(3ᵇ−2^(A(b)−1))⌋，R(n) 为 K(n)+n 与全部 1≤b≤2n 的 U(b) 中的最大值。从正数 x 走 n≥1 步，记两端较小者为 m、较大者为 M。若含两端的 n+1 项互异，均不低于 m，M≤2m 且 m≤R(n)，称此段入选。是否存在自然数 N，使每条入选段都满足 n≤N？不要求回到起点，较小端可在任一侧。若要否定须给出长度无界的入选段。

Open problem of unknown truth. On positive integers T halves even x and sends odd x to (3x+1)/2. For b≥1 put A(b)=1+⌊log₂(3ᵇ)⌋ and J(b)=⌊b·3ᵇ/(2^A(b)−3ᵇ)⌋. Let K(n) be the maximum of J(b) for n<b≤2n. Put U(b)=⌊b·3ᵇ/(3ᵇ−2^(A(b)−1))⌋ and let R(n) be the maximum of K(n)+n and all U(b) with 1≤b≤2n. Start at x≥1 and take n≥1 steps. Write m and M for the smaller and larger endpoints. Select the segment if all n+1 terms are distinct and at least m, M≤2m and m≤R(n). Does a natural N bound n for all selected segments? No return is required, and either endpoint may be the smaller one. A refutation needs selected segments of unbounded length.

### 研究提示

开放问题，真值未知。取定 n 只需检查 x≤2R(n)。长度 1 到 16 均有入选段，这排除了很小的 N。可从全前缀最低点约束筛去不合法的奇偶字，或尝试对入选段证明 n³⁶≤CM⁷ 并单独核实双侧对数输入。正解将推出全部正周期点有界。反例须给出任意长的真入选段，单个大样本不够。非闭合的反例不会单独推翻周期点有界。

Open problem of unknown truth. For a fixed n only x≤2R(n) need be checked. Lengths 1 through 16 all occur, ruling out very small cutoffs. Try enforcing the floor on every prefix of a parity word, or proving n³⁶≤CM⁷ on selected segments and separately verifying the two-sided logarithmic input. A proof would bound all positive periodic points. Refutation takes arbitrarily long actual selected segments. A single large example is insufficient, and nonclosing examples alone would not refute boundedness of periodic points.

这是更强的充分条件，真值未知。cross-periodic 把闭合轨道嵌入筛子，cross-transfers 和 cross-shifts 给出额外的开弧后果。它们都没有给入选段的长度界。固定长度时逐个正整数 $x\le2R(n)$ 计算前 $n$ 步，检查互异、最低点、端点比和半径即可穷尽。对 $n=1,\ldots,16$，入选的起点数依次为 27、6、12、39、8、42、126、25、22、32、11、60、15、9、41、10。即使某一个更大的长度没有入选段，也还要排除后面所有长度。强度较弱的幂界能否在这个真整数类上统一成立仍然未知。

### Lean 目标 · `Conjectures.Collatz.CrossCutoff`

```lean
by
  classical
  exact (let A : ℕ → ℕ := fun b => Nat.log 2 (3 ^ b) + 1;
    let J : ℕ → ℕ := fun b => (b * 3 ^ b) / (2 ^ (A b) - 3 ^ b);
    let K : ℕ → ℕ := fun n => (Finset.Ioc n (2*n)).sup J;
    let U : ℕ → ℕ := fun b => (b * 3 ^ b) / (3 ^ b - 2 ^ (Nat.log 2 (3 ^ b)));
    let R : ℕ → ℕ := fun n => max (K n + n) ((Finset.Icc 1 (2*n)).sup U);
    let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3*x+1)/2;
    let Q : ℕ → ℕ → Prop := fun x n =>
      0 < x ∧ 0 < n ∧ Set.InjOn (fun i : ℕ => T^[i] x) (Set.Iic n) ∧
      (∀ i : ℕ, i ≤ n → min x (T^[n] x) ≤ T^[i] x) ∧
      max x (T^[n] x) ≤ 2 * min x (T^[n] x) ∧ min x (T^[n] x) ≤ R n;
    let cutoff : ℕ → Prop := fun N => ∀ x n : ℕ, Q x n → n ≤ N;
    ∃ N : ℕ, cutoff N)
```
