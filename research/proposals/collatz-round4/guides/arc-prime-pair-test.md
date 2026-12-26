# 两枚素数共同命中中心的误差和周期判据

[第四辑目录](../README.md) · **普通 · 附证明思路** · `L-collatz-arc-prime-pair-test`

## 题面

快捷步 T 偶时折半，奇时取 (3x+1)/2。取非负整数 s,t，D=2^s，D≤h<2D，h≥3 且模 4 余 3。C=(3h+1)/2。取所有奇数 h<x<2h，使某个正整数 m 满足 s≤m≤t，Tᵐx=h 且此前各项均不低于 h。允许回访。令 u=⌈s/25⌉。对 2^(11u)<p<q≤2^(12u) 的素数对，若存在同一个入选 x 使 x≡C 模 pq，称这对命中。N 数全部素数对，B 数命中对。若 C 入选令 I=N，否则 I=0。证明 I≤B 且 (B−I)²⁰≤1408²⁰·2¹⁰·D¹⁹。再证明正周期点有共同上界当且仅当对所有充分大的 s，每个上述 h 和每个 t 都满足 2B<N。

Let T halve evens and send odd x to (3x+1)/2. For integers s,t≥0 put D=2^s. Take D≤h<2D with h≥3 and h≡3 mod 4. Put C=(3h+1)/2. Select odd h<x<2h with Tᵐx=h for some positive integer m with s≤m≤t and no earlier term below h. Revisits are allowed. Set u=⌈s/25⌉. Count N prime pairs 2^(11u)<p<q≤2^(12u) and B pairs for which one selected x satisfies x≡C mod pq. Put I=N if C is selected and I=0 otherwise. Prove I≤B and (B−I)²⁰≤1408²⁰·2¹⁰·D¹⁹. Prove also that positive periodic points are bounded iff 2B<N for all sufficiently large s and all eligible h,t.

## 研究提示

先对已证 arc-minimum-support 取 k 和模数倍率均为 1，估计起点占用的模 D 余类数。对每个非中心偏移，用三个候选素数的乘积已超过偏移绝对值，限制它能贡献的素数对数量。用中心二项式系数估计可用素数数量。回接时从圈的最低点出发，允许绕多周后到达以满足时长下界。请给有限误差和双向归约。有限 t 可任意大，不要求有可计算的统一返回时限，也不能用这个误差界直接宣布所有大层都没有中心。每个大层都需要同一个有效的误差估计。

Apply arc-minimum-support with both parameters k and B equal to one to bound occupied residues modulo D. Three candidate primes already have product above each nonzero displacement. Count primes via the central binomial coefficient. From a cycle minimum allow enough laps to meet the time floor. Establish the finite error estimate and both directions of the reduction. Time cutoffs are arbitrary. The estimate by itself cannot exclude the center on all large layers.

## 纸面论证

An eligible start has an endpoint minimum after at least $s$ steps and is less than twice this minimum. ArcMinimumSupport with $k=B=1$ bounds the number of occupied residues modulo $D$ by $704\sqrt2 D^{19/20}$. Each such residue occurs at most twice in $(h,2h)$.

若中心入选，所有表都命中。若中心未入选，每个偏移满足 $0<|x-C|<D$。三枚不同候选素数之积大于 $2^{33u}\ge 2^s$，故每个起点至多贡献一对。于是 $0\le B-I\le1408\sqrt2D^{19/20}$，取 20 次方即得所求。

For the prime counts one may use the elementary lower bound $\pi(x)\gg x/\ln x$. To see it, put $m=\lfloor x/2\rfloor$. The central binomial coefficient is at least $4^m/(2m+1)$. The exponent of each prime in it is a sum of terms $\lfloor2m/p^j\rfloor-2\lfloor m/p^j\rfloor\in\{0,1\}$, so its prime-power contribution is at most $2m$. Comparing logs gives the bound.

Subtracting at most $2^{11u}$ small primes leaves $\gg 2^{12u}/u$ primes for large $u$. Thus $N\gg 2^{24u}/u^2$. We have $D^{19/20}\le2^{95u/4}$, so the excess divided by $N$ is $O(u^2 2^{-u/4})$. Eventually $2B<N$ holds exactly when the center is absent, uniformly in $h,t$.

Set $C=(3h+1)/2=T(h)$. If $C$ qualifies then $h$ is periodic. Conversely the minimum $h>1$ of any positive cycle is odd, and $h\equiv1\bmod 4$ would give $T^2 h=(3h+1)/4<h$. Thus $h\equiv3\bmod4$, $C$ is odd and $h<C<2h$. Starting at $C$ and following sufficiently many laps yields an admissible time at least $s$ for a finite cutoff $t$. The layers $[2^s,2^{s+1})$ cover every positive integer. A bound on the minima leaves only finitely many cycles because the map is deterministic. This is equivalent to boundedness of all positive periodic points.

[The open estimate](arc-prime-pair-floor.md) asks for independent control of the hits. The reduction alone gives no such estimate.

本题取材于算术观测代数对循环字与真弧的研究。

## 分站已验收的相关成果

- [ArcMinimumSupport](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1afab6207c4d34475b73ecc7a671405880f26423/lean/Conjectures/Collatz/ArcMinimumSupport.lean) · @carl-joseph-lee · `L-collatz-arc-minimum-support`

## Lean 目标

`Conjectures.Collatz.ArcPrimePairTest`

```lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2;
    let hOK : ℕ → ℕ → Prop := fun D h => D ≤ h ∧ h < 2 * D ∧ 3 ≤ h ∧ h % 4 = 3;
    let C : ℕ → ℕ := fun h => (3*h+1)/2;
    let X : ℕ → ℕ → ℕ → Finset ℕ := fun k h t =>
      (Finset.Ioo h (2*h)).filter (fun x => Odd x ∧ ∃ m : ℕ, 0 < m ∧ k ≤ m ∧ m ≤ t ∧
        T^[m] x = h ∧ ∀ i : ℕ, i ≤ m → h ≤ T^[i] x);
    
    let L : ℕ → Finset ℕ := fun s => (Finset.Ioc (2^(11*((s+24)/25))) (2^(12*((s+24)/25)))).filter Nat.Prime;
    let P : ℕ → Finset (ℕ × ℕ) := fun s => (L s ×ˢ L s).filter (fun z => z.1 < z.2);
    let B : ℕ → ℕ → ℕ → ℕ := fun s h t => ((P s).filter (fun z => ∃ x ∈ X s h t,
      x % (z.1*z.2) = C h % (z.1*z.2))).card;
    
    (∀ s h t : ℕ, hOK (2^s) h →
      let I : ℕ := if C h ∈ X s h t then (P s).card else 0;
      I ≤ B s h t ∧ ((B s h t - I) : ℕ) ^ 20 ≤ 1408 ^ 20 * 2 ^ 10 * (2^s)^19) ∧
    ((∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → T^[p] x = x → x ≤ M) ↔ (∃ S : ℕ, ∀ s h t : ℕ, S ≤ s → hOK (2^s) h → 2 * B s h t < (P s).card)))
```
