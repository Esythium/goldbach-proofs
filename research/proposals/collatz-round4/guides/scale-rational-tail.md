# 在高处用有理值函数精确消去加法项

[第四辑目录](../README.md) · **挑战 · 开放** · `L-collatz-scale-rational-tail`

## 题面

开放问题。快捷步 T 偶时折半，奇时取 (3x+1)/2。令 c(x) 在偶数处为 1，在奇数处为 3。是否对每个实数 ε>0，都有正整数 N，使每个整数 H≥N 都存在有理值函数 V，对所有整数 x≥H 满足 x≤V(x)≤(1+ε)x，且只要 T(x)≥H 就有 2V(T(x))=c(x)V(x)？V 可依赖 ε 和 H，分母不限，落到 H 以下的边不受约束。

Open problem. Let T halve evens and send odd x to (3x+1)/2. Set c(x)=1 for even inputs and 3 for odd inputs. For each real ε>0 is there a positive integer N such that for every integer H≥N a rational-valued function V satisfies x≤V(x)≤(1+ε)x for all integers x≥H and 2V(T(x))=c(x)V(x) whenever x≥H and T(x)≥H? The function can depend on ε and H. Denominators are unrestricted.

## 研究提示

开放。scale-rational-correction 已证明自由分母版本等价于正周期点有界。先沿仍在高处的一条边传递允许的有理区间，再检查汇合点能否只选一个值。恒等函数在保留的奇边上相差 1。将分母限制为奇数或 3 的幂还要排除逃逸，不能在这里添加。全称构造将证明正周期点有界。反驳要固定某个 ε>0，证明任意高处都有一个 H 不可能同时满足所有边，结论为正周期点无界。在不同轨道的公共末点不能分别赋值。

Open. scale-rational-correction proves equivalence with bounded positive periodic points for free denominators. Transport admissible rational intervals along one retained edge, then enforce one common value at each merge. The identity function misses an odd edge by one. Requiring odd or power-of-three denominators also imposes recurrence. A proof establishes boundedness. A refutation needs one ε>0 and arbitrarily high cutoffs H admitting no simultaneous solution. It would imply unbounded periodic points.

## 开放端与已有归约

F₃ 为全体正周期点有共同上界。

On a path of length $a$ staying above the cutoff with $k$ odd inputs, a solution must satisfy $2^a V(T^a x)=3^k V(x)$. This gives constraints in both directions at a merge. An infinite family of compatible finite subsystems over the reals need not supply a common rational choice. The verified equivalence in the first clause of the reference uses **no** additional denominator restriction.

每条保留边上的等式必须严格成立。若一整个正圈都在截断以上，整周相乘会要求 $2^a=3^k$，不可能成立。仅逐点近似实值解无法保证边等式。

## 分站已验收的相关成果

- [ScaleRationalCorrection](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/feebb451c861343565309e81595a97110dd09505/lean/Conjectures/Collatz/ScaleRationalCorrection.lean) · @shakecrane · `L-collatz-scale-rational-correction`

## Lean 目标

`Conjectures.Collatz.ScaleRationalTail`

```lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2;
    let c : ℕ → ℚ := fun x => if x % 2 = 0 then 1 else 3;
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ ∀ H : ℕ, N ≤ H →
      ∃ V : ℕ → ℚ, ∀ x : ℕ, H ≤ x →
        (x : ℝ) ≤ (V x : ℝ) ∧ (V x : ℝ) ≤ (1 + ε) * (x : ℝ) ∧
        (H ≤ T x → 2 * V (T x) = c x * V x))
```
