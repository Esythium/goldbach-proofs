# Collatz · drift

[补卷索引](../README.md) · [第三辑普通题](https://github.com/Esythium/goldbach-proofs/tree/d85e26421826c4ab355f571fb1e00c24cccb9165/research/proposals/collatz-round3)

## drift-resonance

**挑战 · 开放** · `L-collatz-drift-resonance`

### 有限盒奇末点在近共振频率上的一致小阶

正整数上 T 把偶数减半，奇数 x 变为 (3x+1)/2。取整数 B≥0，从 1 到 B 各走 B 步，仅保留从第 0 步至第 B 步始终不超过 B 的路径。记 A_B 为这些路径的奇数末点集合，重复值只计一次。令 U(x)=exp(2πi log₂x)，P_B(h)=∑_{x∈A_B}U(x)^h。对正整数 H，记 R_H 为 1 至 2H 中满足 H|1−U(3)^h|¹⁰⁰≤1 的整数 h。这是开放问题，真值未知。求证或推翻以下命题，对每个实数 ε>0 都存在自然数 N，使所有 H≥max(1,N) 和所有 B≥0 同时满足 ∑_{h∈R_H}|P_B(h)|≤εH。推翻需固定 ε>0，使任意大的 H 各能配到某个 B 令左边严格大于 εH。

Let T halve an even positive integer and send odd x to (3x+1)/2. For each integer B≥0 start at every integer from 1 to B, run B steps, and retain paths staying at most B at times 0 through B inclusive. Let A_B be the set of distinct odd final values. Put U(x)=exp(2πi log₂x), P_B(h)=∑_{x∈A_B}U(x)^h. For an integer H≥1 let R_H consist of integers h from 1 to 2H with H|1−U(3)^h|¹⁰⁰≤1. This problem is open and its truth value is unknown. Prove or disprove that for each real ε>0 there is a natural number N such that ∑_{h∈R_H}|P_B(h)|≤εH for every H≥max(1,N) and every B≥0. A refutation requires a fixed ε>0 and arbitrarily large H, each paired with some B for which the sum is strictly greater than εH.

### 研究提示

开放问题，真值未知。固定盒的结论已由频率稀疏性得到。整数表可满足更强的加权平方和界却在一个频率上达到线性大小。建议从整圈按奇步数和对数漂移分组，保留各圈的相位。尚未排除闭合关系给出额外抵消。全体盒一致的证明会推出正周期点有界，固定正比例的无界频率尺度反例须来自真实盒，届时有无穷多个正周期。仅求逐频界还缺统一求和。

This is open and its truth value is unknown. Sparsity settles a fixed box. Integer sets can obey an even stronger weighted square bound and have a linear signal at a single frequency. Group whole cycles by odd count and logarithmic drift while retaining their phases. Further cancellation from exact closure remains possible. A uniform proof would bound all positive periodic points. A counterexample with fixed positive proportion at unbounded scales must use actual boxes and would imply infinitely many positive cycles. Bounds at each fixed frequency leave the summation unresolved.

这是开放命题，真值未知。与正周期点有界的双向归约见 drift-cutoff。正向只需有限个点和 $|R_H|=o(H)$，反向要使 $H=|A_B|$ 一起增长。故反例要求固定 $\varepsilon>0$，对任意阈值都给出更大的 $H$ 和某个 $B$ 使左边严格超过 $\varepsilon H$。固定 $B$ 时简单计数已足够。

已核查两条途径。其一，由整圈恒等式及 $|U(3x+1)^h-U(3x)^h|\le 2\pi h/(3x\ln 2)$ 得 $D(h)|P_B(h)|\ll h\sum_{x\in A_B}1/x\ll h$，因为正周期点的 $19/20$ 次倒数和有限。逐个固定频率确有一致界，但 $D(h)$ 趋小时除法损失很大。其二，整圈平方和估计已把大部分频率控制到 $o(H^2)$，可是在另一个只要求整数表的模型中，即使指数降至 $5/3$ 也允许一个近共振频率单独达到线性振幅，见 drift-grid。该模型没有检验实际的 $T$ 置换关系。

一条可检验的尝试是对每个圈保留完整复数和，按奇步数 $K$ 和漂移 $\Delta=A-K\log_2 3$ 分类。由 $K$ 次奇步的逐步累积，轨道的对数相位与公差 $\log_2 3$ 的等差列相差至多 $\Delta$。因此每个圈可用几何和代替，振幅误差至多 $2\pi hK\Delta$。要覆盖所有 $h\in R_H$，还需解决 $h\Delta$ 不小时的真实次序，以及多个圈相位相加的情形。这里没有排除更强的真实闭合约束，也没有证明目标。

### Lean 目标 · `Conjectures.Collatz.DriftResonance`

```lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun n x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) n; let U : ℕ → ℂ := fun x => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((Real.log (x : ℝ) / Real.log 2 : ℝ) : ℂ)); let D : ℕ → ℝ := fun h => ‖1 - (U 3) ^ h‖; let R : ℕ → Finset ℕ := fun H => (Finset.Icc 1 (2 * H)).filter (fun h => (H : ℝ) * D h ^ 100 ≤ 1); let P : Finset ℕ → ℕ → ℂ := fun S h => ∑ y ∈ S, U y ^ h; let A : ℕ → Finset ℕ := fun B => ((((Finset.Icc 1 B).filter (fun y => ∀ i : ℕ, i ≤ B → X i y ≤ B)).image (X B)).filter (fun y => y % 2 = 1)); ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ H B : ℕ, 1 ≤ H → N ≤ H → (∑ h ∈ R H, ‖P (A B) h‖) ≤ ε * (H : ℝ))
```
