# 任意高处区间内的固定错位与相位总权

[第四辑目录](../README.md) · **普通 · 附证明思路** · `L-collatz-bridge-interval-mass`

## 题面

快捷步 T 偶时折半，奇时取 (3x+1)/2。取整数 H≥L≥1，遍历 H≤h<H+L 中 h≥3 且模 4 余 3 的整数。奇数 h<x<2h 经 n≥1 步到 h 且此前各项均大于 h，记一条 (x,n)。证明对每个整数 J，有记录满足 3h+1=2x+4J 的 h 至多 3200L^(19/20) 个。另为每个 h 任取非负整数截断 tₕ 和非负整数值函数 aₕ。对 n≤tₕ 的记录，K 数含两端的奇数项，I 对这些项 y 合计 ⌊8Kh/(3y)⌋，Z=h(K ln3+I/(8Kh)−aₕ(x) ln2)。证明对这些 h 和记录合计 1/(1+16Z²) 至多为 4300L^(19/20)。

Let T halve evens and send odd x to (3x+1)/2. For integers H≥L≥1 take H≤h<H+L with h≥3 and h≡3 mod 4. Record (x,n) for odd h<x<2h reaching h at step n≥1 with all earlier terms above h. For each integer J prove that at most 3200L^(19/20) heights have a record with 3h+1=2x+4J. Choose any nonnegative integer cutoffs tₕ and functions aₕ to nonnegative integers. For n≤tₕ count odd terms K including both ends and sum ⌊8Kh/(3y)⌋ over them as I. Set Z=h(K ln3+I/(8Kh)−aₕ(x) ln2). Prove the sum of 1/(1+16Z²) over these heights and records is at most 4300L^(19/20).

## 研究提示

先在 ⌊log₂L⌋ 处分时长。已证 arc-minimum-support 控制长段起点的余类数。短段固定输入字再代入错位式，只剩一个可能的高度，可用二项式权估计。沿 bridge-tail-sieve 的逐项对数估计控制非零错位权，中心项单列。导读补齐所需中间不等式。请证明两个同时对区间起点和错位一致的界。它们限制单位错位和总权大值的异常高度分布，即使密度趋零也仍可能有无穷多个例外。各行的时间截断和取整函数无需相同。

Split durations at ⌊log₂L⌋. Use arc-minimum-support for long paths. Each short parity word permits at most one height per offset. Weight these words by their odd counts. The guide derives the pointwise log estimate used in bridge-tail-sieve. Sum nonzero offsets separately from the center. Prove both bounds with constants uniform in height and offset. They constrain exceptional heights in the unit layer and mass problems. Zero density alone still allows infinitely many exceptions.

## 纸面论证

令 $s=\lfloor\log_2 L\rfloor,\ d=2^s$。固定 $J$ 后，$x=C-2J,\ C=(3h+1)/2$，记录只能是首次到达。

**长段。** 当 $n\ge s$，对 ArcMinimumSupport 取 $k=B=1$，模数 $d$。起点满足最小值和高度比条件。全部高度合起来至多占 $704\sqrt{2}\,d^{19/20}$ 个余类。随 $h$ 增加，$x$ 严增且总跨度小于 $3L/2<3d$，故每类至多三处。

**短段。** 固定长度 $1\le n<s$ 以及输入奇偶字。设 $w$ 个奇输入。仿射展开给
$$
 2^nh=3^w x+b,\qquad 0\le b\le 3^w(2^n-1).
$$
逐步展开时，第 $i$ 日若为奇输入，加项为 $2^i$ 乘以后续奇步带来的 3 的幂。代入 $x$ 后有
$$
 (2^{n+1}-3^{w+1})h=3^w(1-4J)+2b.
$$
左端系数非零，故每字最多一个 $h$。由 $x<2h,\ 2^n\le h$ 得 $2^n<4\cdot3^w$。用 $3^{147}<2^{233}$ 得 $w>147n/233-2$。取 $z=12/7,\ \lambda=2^{19/20}$。给每字权 $z^w$，用二项展开知可用字数至多 $z^2((1+z)z^{-147/233})^n<z^2\lambda^n$。严格比较化为 $19^{4660}<2^{4427}7^{1720}12^{2940}$。几何求和至多 $4d^{19/20}$，因为 $z^2/(\lambda-1)<4$。连同长段得第一界，$s=0$ 时短段为空。

**整表。** 含终点再走一步，得到
$$
 K\ln3+\sum_{y\ {\rm odd}}\ln(1+1/(3y))=(n+1)\ln2+\ln(C/x).
$$
各项互异，否则同一 $h$ 会提前到达。把对数换成 $1/(3y)$ 所增加的量介于 0 与 $\sum_y1/(18y^2)\le(1/h^2+1/(2h))/18\le1/(8h)$，这里按奇数间距 2 积分比较。取整损失也介于 0 与 $1/(8h)$，方向相反，合并误差至多 $1/(8h)$。

有 $|J|\le h/4$。若 $a_h(x)=n+1$，由 $|\ln(C/x)|\ge|C-x|/\max(C,x)$ 得 $h|\ln(C/x)|\ge|J|$。其余整数平移只需比较相邻两项，$2C/x>3/2,\ 2x/C>4/3$，且 $\ln(4/3)>1/4$。故 $J\ne0$ 时 $|Z|\ge7|J|/8$，权至多 $4/(49J^2)$。中心权至多 1。按有符号错位求和，用 $\sum_{j\ge1}1/j^2\le2$，系数至多 $3200(1+16/49)<4300$。截断与取整函数可以逐行改变。

## 分站已验收的相关成果

- [ArcMinimumSupport](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1afab6207c4d34475b73ecc7a671405880f26423/lean/Conjectures/Collatz/ArcMinimumSupport.lean) · @carl-joseph-lee · `L-collatz-arc-minimum-support`
- [BridgeTailSieve](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/57d846f425398b34c7f387ae49b2ae05f8991754/lean/Conjectures/Collatz/BridgeTailSieve.lean) · @newkingbol · `L-collatz-bridge-tail-sieve`

## Lean 目标

`Conjectures.Collatz.BridgeIntervalMass`

```lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let Arc : ℕ → ℕ → ℕ → Prop := fun h x n => h < x ∧ x < 2 * h ∧ x % 2 = 1 ∧ 0 < n ∧ X n x = h ∧ ∀ i < n, h < X i x; let O : ℕ → ℕ → Finset ℕ := fun x n => (Finset.range (n + 1)).filter (fun i => X i x % 2 = 1); let F : ℕ → ℕ → ℕ → ℕ → ℝ := fun h x n b => let k := (O x n).card; let q := ∑ i ∈ O x n, (8 * k * h) / (3 * b * X i x); (k : ℝ) * Real.log 3 + (b : ℝ) * (q : ℝ) / (8 * (k : ℝ) * (h : ℝ)); let S : ℕ → ℕ → Finset (ℕ × ℕ) := fun h t => ((Finset.Ioo h (2 * h)).product (Finset.Icc 1 t)).filter (fun z => Arc h z.1 z.2); let W : ℕ → (ℕ → ℕ) → ℕ × ℕ → ℝ := fun h a z => 1 / (1 + 16 * ((h : ℝ) * (F h z.1 z.2 1 - (a z.1 : ℝ) * Real.log 2)) ^ 2); 
    let Hs : ℕ → ℕ → Finset ℕ := fun H L => (Finset.Ico H (H+L)).filter (fun h => 3 ≤ h ∧ h % 4 = 3);
    let Hit : ℕ → ℤ → Prop := fun h J => ∃ x n : ℕ, Arc h x n ∧ 3 * (h : ℤ) + 1 = 2 * (x : ℤ) + 4 * J;
    ∀ H L : ℕ, 0 < L → L ≤ H →
      (∀ J : ℤ, (((Hs H L).filter (fun h => Hit h J)).card : ℝ) ≤ 3200 * (L : ℝ) ^ ((19 : ℝ) / 20)) ∧
      (∀ (t : ℕ → ℕ) (a : ℕ → ℕ → ℕ),
        (∑ h ∈ Hs H L, ∑ z ∈ S h (t h), W h (a h) z) ≤ 4300 * (L : ℝ) ^ ((19 : ℝ) / 20)))
```
