# 本原真圈的奇步数六次方与最低点

[第四辑目录](../README.md) · **挑战 · 开放** · `L-collatz-peak-primitive-sixth`

## 题面

开放问题，真值未知。快捷步 T 偶时折半，奇时取 (3x+1)/2。在正整数中，设 m 经 a≥1 步回到自身，且所有中间日 i=1,…,a−1 的值都严格大于 m。记 K 为第 0 至 a−1 日输入中奇数的个数。是否存在同一个正整数 C，使全部这样的 m,a 都有 K⁶≤Cm？仅计从最低点出发的第一周，不允许把重复绕圈的次数计入 K。

Open problem. Let T halve evens and send odd x to (3x+1)/2. Suppose a positive integer m returns to itself after a≥1 steps and each intermediate value at times 1 through a−1 is strictly above m. Let K count the odd inputs at times 0 through a−1. Is there one positive integer C such that K⁶≤Cm for every such m,a? Use the first full lap from the minimum. Repeated laps are excluded.

## 研究提示

开放，真值未知。先把整周各步的倍率相乘，得到正对数差 a ln2−K ln3≤K/(3m)。站上 basin-affine-fit 的对数分离下界给 m 至多为常数乘 K^(11/2)，须另找约束来反向控制 K⁶/m，例如按谷的位置分配整周代价。统一六次界可使 K、最低点和峰同时有界。反驳要对每个 C 找到比值更大的真圈，将否定正周期点有界性。把平凡圈重复多周确可任意放大比值，已被严格最低条件排除。必须对同一圈计数和取最低点。

Open. Multiply the one-lap ratios to get 0<a ln2−K ln3≤K/(3m). Log separation in basin-affine-fit gives m at most a constant times K^(11/2). Seek an independent estimate of K⁶/m, for instance by grouping valleys on the same lap. A uniform bound forces bounded K, minimum and peak. To refute it, exhibit genuine cycles with unbounded ratios, which would disprove boundedness of positive periodic points. Repeating the trivial cycle artificially inflates K and violates the strict minimum test.

## 开放端与已有归约

F₃ 为全体正周期点有共同上界。

Write $x_i=T^i m$. No earlier return is possible. There is at least one odd input since repeated halving of a positive even input cannot close a lap by itself. The positive logarithmic gap is
$$
 a\log 2-K\log 3=\sum_{i<a,\ x_i\ \mathrm{odd}}\log(1+1/(3x_i))\le K/(3m).
$$
The verified lemma `BasinLog.log_ratio_separation` gives a lower bound $c(\log 2) K^{-9/2}$ with a fixed $c>0$. Therefore $m\le K^{11/2}/(3c\log 2)$. The conjectured inequality would imply $\sqrt K\le C/(3c\log 2)$ and every point on the cycle is at most $2^K m$. Conversely finitely many positive periodic points give only finitely many first laps. Choose a common positive integer above their ratios.

这是对 $F_3$ 的双向归约。所缺的一端是统一六次方界。已有整数筛对开弧也提出了时长问题，而这里强制回到同一个最低点。推广到没有回程的轨道段会改变问题。平凡圈 $1,2$ 的 $K=1$。

## 分站已验收的相关成果

- [BasinAffineFit](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/08ecde03ffbad235b3f4045633d569255cc5bf73/lean/Conjectures/Collatz/BasinAffineFit.lean) · @carl-joseph-lee · `L-collatz-basin-affine-fit`

## Lean 目标

`Conjectures.Collatz.PeakPrimitiveSixth`

```lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2;
    ∃ C : ℕ, 0 < C ∧ ∀ m a : ℕ, 0 < m → 0 < a → T^[a] m = m →
      (∀ i : ℕ, 0 < i → i < a → m < T^[i] m) →
      (((Finset.range a).filter (fun i => T^[i] m % 2 = 1)).card) ^ 6 ≤ C * m)
```
