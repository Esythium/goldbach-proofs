# 几何逆树在增长深度上的一致二阶展开

[第四辑目录](../README.md) · **普通 · 附证明思路** · `L-collatz-inverse-quadratic-depth`

## 题面

取不被 3 整除的正整数 z。对正整数 b，若 2ᵇz 模 9 为 4 或 7 则称 b 合法，记 zᵦ=(2ᵇz−1)/3。对 0<δ<1 令 Pf(z)=3δΣ(1−δ)^(b−1)f(zᵦ)，对合法 b 求和，Hⱼ=Pʲ1。γ=(7−所有不超过 6 的合法 b 之和)/2。对合法 b≤18 及在 zᵦ 合法的 c≤6，合计二项式系数 C(b+c−2,2) 得 S。令 B=(9S−7551+1188γ)/108。证明对每个 0<η<1/(2 ln3)，存在 0<ε<1 及 K>0，使 0<δ<ε 时对上述所有 z 和 2≤j≤exp((1/(2 ln3)−η)ln²(1/δ)) 的整数 j 都有 |Hⱼ(z)−1−δγ−δ²B|≤Kδ³。

For positive z prime to 3 allow b≥1 if 2ᵇz mod 9 is 4 or 7 and put zᵦ=(2ᵇz−1)/3. Set Pf(z)=3δΣ(1−δ)^(b−1)f(zᵦ) over allowed b and Hⱼ=Pʲ1. Let γ=(7−sum of allowed b≤6)/2. Sum binomial(b+c−2,2) over allowed b≤18 and c≤6 allowed at zᵦ to get S. Put B=(9S−7551+1188γ)/108. For each 0<η<1/(2 ln3) prove there are 0<ε<1 and K>0 such that for 0<δ<ε, all such z and integers 2≤j≤exp((1/(2 ln3)−η)ln²(1/δ)) satisfy |Hⱼ(z)−1−δγ−δ²B|≤Kδ³.

## 研究提示

先把两层的几何和按 18 和 6 的周期相加以确定二阶系数。对相邻深度之差，利用单位余类平均为零消去一整周期常项。已证 inverse-sublinear-bias 和 inverse-geometric-test 合用可控制全深度的一阶误差及正算子的幂。把前段递推和尾段估计接在同一截断处。请证明对 z 和增长深度同时一致的三次余项。深度 1 在 z=1 的二阶系数已经不同，不能包含。该命题没有给出任意深度的三次余项。

Sum the first two levels by periods 18 and 6 to find the coefficient. For successive depth differences use mean zero on unit residues to cancel the constant over a period. inverse-sublinear-bias and inverse-geometric-test together bound all powers of the positive operator on units. Join the initial recursion to this bound at a common cutoff. Prove the cubic remainder uniformly for the stated depths and targets. Depth one has another coefficient at z=1. Unrestricted depths are left open.

## 纸面论证

Put $t=1-\delta$. Only values at units matter. InverseSublinearBias supplies the premise of InverseGeometricTest. Thus $H_j=1+\delta\gamma+O(\delta^2)$ uniformly for $j\ge1$ and all units. In particular $H_j\le2$ for all $j\ge0$ when $\delta$ is sufficiently small. Positivity gives $\|P^j f\|_\infty\le2\|f\|_\infty$ on bounded functions on units. All geometric sums here converge absolutely.

**两个固定层。** 合法条件对第一个指数按模 6 循环。要再读下一层，需要知道 $z_b\bmod9$，故先按模 18 分组，再按模 6。对每一个单位 $z$，有 6 个合法的 $b\le18$，每个给 2 个合法的 $c\le6$。计这 12 对的重数得
$$
 H_2(z)=\frac{9\sum_{(b,c)}t^{b+c-2}}{(1-t^{18})(1-t^6)/\delta^2}.
$$
分母是 $108-1188\delta+7551\delta^2+O(\delta^3)$，分子二次系数是 $9S$。常数项与一次项由上面的一致估计确定，比较系数即得 $B$。所有分支只依赖 $z\bmod 27$，故余项一致。$z=1$ 时 $H_1$ 的二次系数为 $-7/12$，$H_2$ 为 $-13/12$。$z=4,13$ 给 $H_2$ 的二次系数 $-19/12,17/12$。后二者模 9 相同。

**零均值递推。** 设 $f$ 只依赖模 $3^m$ 的单位类，$m\ge1$。则 $Pf$ 只依赖模 $3^{m+1}$ 的单位类，且保持归一平均。对每个固定 $b$，由 $2^bz=3u+1\bmod 3^{m+1}$，合格的 $z$ 与模 $3^m$ 的单位 $u$ 一一对应。两层类数的比为 3，和前置系数的 3 抵消。几何概率权总和为 1。

令 $L=2\cdot3^m$。连续立方给 $v_3(4^{3^i}-1)=i+1$，故 2 模 $3^{m+1}$ 的阶为 $L$。固定单位 $z$，在完整周期内，合法的 $L/3$ 个位置遍历所有下层单位。若 $f$ 均值为零，周期和中可把 $t^{b-1}$ 换为 $t^{b-1}-1$。其绝对值不超过 $1-t^L$，抵消几何求和分母后得到 $\|Pf\|_\infty\le L\delta\|f\|_\infty$。

**允许的深度。** 设 $\Delta_i=H_{i+1}-H_i$。它是模 $3^{i+2}$ 的零均值函数，$\|\Delta_0\|_\infty=O(\delta)$，故
$$
 \|\Delta_i\|_\infty\le C_0\delta(2\delta)^i3^{i(i+3)/2}.
$$
置 $s=\ln(1/\delta),\ J=\lfloor s/\ln 3\rfloor-3$。取 $\delta$ 足够小，使 $J\ge3$。从指标 $i$ 到 $i+1$ 的上界比为 $2\delta 3^{i+2}$，当 $i\le J-1$ 时至多 $2/9$。因此指标从 2 至 $J-1$ 的和为 $O(\delta^3)$，任意较短前段同样成立。代入 $J$ 得
$$
 \|\Delta_J\|_\infty\le\exp(-s^2/(2\ln 3)+O(s)).
$$
后续每项用正算子幂界至多为其两倍。到题定深度，尾和至多 $O(\exp(-\eta s^2+O(s)))=o(\delta^3)$。由望远镜求和接回 $H_2$。

## 分站已验收的相关成果

- [InverseSublinearBias](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/17021378c68e8a11b5da4e2f8f80a5d9e4704cc2/lean/Conjectures/Collatz/InverseSublinearBias.lean) · @fchvvjchvccj-cmyk · `L-collatz-inverse-sublinear-bias`
- [InverseGeometricTest](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/18ded8edb9e50cf97953e0e2f80602c1b51e5715/lean/Conjectures/Collatz/InverseGeometricTest.lean) · @hsy991008 · `L-collatz-inverse-geometric-test`

## Lean 目标

`Conjectures.Collatz.InverseQuadraticDepth`

```lean
by
  classical
  exact (let g : ℕ → ℝ := fun z => let A := (Finset.Icc 1 6).filter (fun b : ℕ => 2 ^ b * z % 9 ∈ ({4, 7} : Finset ℕ)); (7 - (A.sum (fun b => (b : ℝ)))) / 2; let P : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun t f z => 3 * (1 - t) * (∑' j : ℕ, if 2 ^ (j+1) * z % 9 ∈ ({4, 7} : Finset ℕ) then t ^ j * f ((2 ^ (j+1) * z - 1) / 3) else 0); let H : ℝ → ℕ → ℕ → ℝ := fun t k z => ((P t)^[k]) (fun _ : ℕ => (1 : ℝ)) z; 
    let L : ℕ → Finset (ℕ × ℕ) := fun z =>
      ((Finset.Icc 1 18 ×ˢ Finset.Icc 1 6) : Finset (ℕ × ℕ)).filter (fun bc =>
        2^bc.1 * z % 9 ∈ ({4, 7} : Finset ℕ) ∧
        2^bc.2 * ((2^bc.1 * z - 1) / 3) % 9 ∈ ({4, 7} : Finset ℕ));
    let c : ℕ → ℝ := fun z =>
      (9 * (∑ bc ∈ L z, (Nat.choose (bc.1 + bc.2 - 2) 2 : ℝ)) - 7551 + 1188 * g z) / 108;
    ∀ η : ℝ, 0 < η → η < 1 / (2 * Real.log 3) → ∃ ε K : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < K ∧
      ∀ (δ : ℝ) (j z : ℕ), 0 < δ → δ < ε → z % 3 ≠ 0 → 2 ≤ j →
      (j : ℝ) ≤ Real.exp ((1 / (2 * Real.log 3) - η) * (Real.log (1 / δ)) ^ 2) →
      |H (1 - δ) j z - 1 - δ * g z - δ^2 * c z| ≤ K * δ^3)
```
