# Collatz · arc

[补卷索引](../README.md) · [第三辑普通题](https://github.com/Esythium/goldbach-proofs/tree/d85e26421826c4ab355f571fb1e00c24cccb9165/research/proposals/collatz-round3)

## arc-lift-record

**挑战 · 开放** · `L-collatz-arc-lift-record`

### 首个异常步与严格新低点之间的统一估计

开放问题，真值未知。是否存在自然数 Y，使以下结论对所有 d≥1 成立？取 d+1 个互异正奇点 x₀,…,x_d，以 2^aᵢ xᵢ₊₁=3xᵢ+1 相连，aᵢ 是正整数，A 为 d 个赋值的和。末点 y=x_d≥Y 严格小于此前所有点，且 4y≤x₀≤5y，a₀≥3。是否总有 4·3^d(y+d)≤y·2^A？不要求更早各点相对起点的大小次序。不等式允许等号。

Open problem of unknown truth. Does there exist a natural number Y with the following property for every d≥1? Take d+1 distinct positive odd points x₀,…,x_d with 2^aᵢ xᵢ₊₁=3xᵢ+1 for positive integral exponents of total A. The final point y=x_d≥Y is strictly smaller than every earlier point, 4y≤x₀≤5y and a₀≥3. Must 4·3^d(y+d)≤y·2^A? There is no requirement on the order of the intermediate points relative to the start. Equality is allowed.

### 研究提示

开放问题，真值未知。由 arc-lift-budget 可先只查 x₀=4v+1 且 0≤v−y<d 的弧。起点不超过 100 万的完整检查找到 5 条违例，其中 4 条 v>y，故不能取 Y=1，也不能把违例都当成周期。可先分离 v>y 的短距离下降与 v=y 的回返。证明统一阈值即可由 arc-lift-finiteness 推出正周期点整体有界。反驳需要末点无界的真实合格违例，届时失效的是这条开弧路线。固定长度或有限反例都不足以判定。

Open problem of unknown truth. By arc-lift-budget, start with x₀=4v+1 and 0≤v−y<d. Exhaustion through start 1,000,000 found five failures, four with v>y. Thus Y=1 fails and a violation need not encode a cycle. Separate small positive drops v−y from actual returns. A uniform threshold implies bounded positive periodic points by arc-lift-finiteness. Refutation requires genuine admissible failures with unbounded final points. It would rule out this open path route alone. Fixed lengths or finitely many examples do not settle the question.

开放，真值未知。令 E=y·2^A/(4·3^d)。arc-lift-budget 给 v+1/3≤E≤v(1+d/(3y))。故失败 E<y+d 必有 0≤v−y<d，反过来只要 3y(v−y)+vd<3yd 就必失败。特别地，v=y 给周期回返，v>y 还须独立处理。在 v≥y+2 时，d≤2 自动无违例。对于每个固定 d，因 2^A>4·3^d，E−y≥y/(4·3^d)，故 y≥4d·3^d 足够。缺口是 d 无界时的统一阈值。
有限复算按 5,13,…≤10⁶ 枚举起点，逐个精确取奇后继，至重复或 5xᵢ<x₀ 终止。重复后已不可能全体互异，后一条件后即使回升，新的严格最低点也不再满足比例。逐次检查严格新低与两个比值限制，共得 15432 弧。违反者按 (x₀,y,d,A) 为 (5,1,1,4)、(109,23,37,61)、(253,61,34,56)、(285,61,32,53)、(381,91,5,10)。例如最后一条 381→143→215→323→485→91，赋值为 3,1,1,1,4。此表不能推出 Y=92。否定本题须构造末点无界的合格违例，未必推翻 F₃。

### Lean 目标 · `Conjectures.Collatz.ArcLiftRecord`

```lean
by
  classical
  exact (let path := fun (d : ℕ) (x a : ℕ → ℕ) =>
      0 < d ∧ Set.InjOn x (Set.Iic d) ∧
      (∀ i ≤ d, x i % 2 = 1) ∧
      (∀ i < d, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    let drop := fun (d : ℕ) (x a : ℕ → ℕ) =>
      path d x a ∧ (∀ i < d, x d < x i) ∧ 4 * x d ≤ x 0 ∧ x 0 ≤ 5 * x d ∧ 3 ≤ a 0;
    let bound := fun (Y : ℕ) =>
      ∀ (d : ℕ) (x a : ℕ → ℕ), drop d x a → Y ≤ x d →
        4 * 3 ^ d * (x d + d) ≤ x d * 2 ^ (∑ i ∈ Finset.range d, a i);
    ∃ Y : ℕ, bound Y)
```
