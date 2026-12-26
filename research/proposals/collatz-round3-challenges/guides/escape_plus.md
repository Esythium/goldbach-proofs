# Collatz · escape_plus

[补卷索引](../README.md) · [第三辑普通题](https://github.com/Esythium/goldbach-proofs/tree/d85e26421826c4ab355f571fb1e00c24cccb9165/research/proposals/collatz-round3)

## escape-fork-uniform

**挑战 · 开放** · `L-collatz-escape-fork-uniform`

### 任意两条有限简单支首次会合的奇输入数差

开放问题，真值未知。正整数上的 T 在偶数处取半，把奇数 y 送到 (3y+1)/2。从正整数 x,y 分别走 i,j 步，i,j 为正整数。若每支含端点的各项互异，且两支末点相同、倒数第二项不同，称为双支会合。令 d 为两支奇输入数之差的绝对值。是否存在统一非负整数 D，使所有双支会合满足 d²⁰≤D max(x,y)？会合点高度、会合后的行为以及两个起点的比值均不限制。

Open problem, truth unknown. On positive integers T halves even inputs and sends odd y to (3y+1)/2. Start at positive integers x,y and take i,j steps respectively with i,j positive. Call this a fork if each path has distinct terms including its endpoints, the paths end together and their penultimate terms differ. Let d be the absolute difference of their odd input counts. Does there exist a nonnegative integer D such that every fork satisfies d²⁰≤D max(x,y)? There is no restriction on the height of the meeting point, future evolution or ratio of the starts.

### 研究提示

开放问题，真值未知。一支走一步的子问题等价于所有简单段按端点控制时长。可先在该假设下研究两支均长且会合点远高于起点的情形，按奇前驱与偶前驱分组。起点均不超过 1024 的样本中确有两支均长且高处会合的例子。正解须给出对全部起点有效的常数，反例须使 d²⁰/max(x,y) 无界。若成立可控制有限会合时差，也涵盖无重复轨道的首会合双支。失败时仍可能有单段时间界。

Open problem, truth unknown. The one step arm case is equivalent to a duration bound for all simple paths in terms of their endpoints. Assuming that bound, study two longer arms meeting far above both starts, separating odd and even predecessors. Examples of two longer arms meeting above both starts occur already below 1024. A proof needs a uniform constant. Disproof requires unbounded d²⁰/max(x,y). A positive result would control finite forks including first meetings of injective trajectories with positive dates. Failure could still leave the single path bound valid.

每个 x=1,…,1024 逐步生成到首次重复之前。在每个正日期记录起点、日期、累计奇输入数，按末值和末步输入奇偶分组。同一末值在一种奇偶下至多有一个前驱，故将偶组和奇组作笛卡尔积恰计所有双支会合，每对只取偶支在前。若两支更早有公共项，到共同末值的剩余长度必相同，否则一支会重复末值，长度相同又使最后一步相同。因此这里确为首次会合。共得 489825 对，最大比值 65²⁰/871 来自 16 与 871 分别走 1、110 步至 8。末值严格高于两起点的有 8257 对。其中 871 与 683 分别走 90、4 步到 1154，奇输入数为 57、3。

固定两个起点的会合数仍然有限。若任一轨道有重复，其简单前缀长度有界，另一支对每个末值至多首次命中一次。若二者均无限单射，一次相遇后只能同步前移，故前驱不同的会合至多一次。反例要求起点上界也趋于无穷。

一支走一步的情形已足以推出所有简单段时长界，证明见 escape-fork-short。故若该子问题得证，则末值 z≤A max(x,y) 对任何固定 A 都可由两支时长界解决。剩下的是 z/max(x,y) 无界、两支均长时的奇输入数差。估计两支各自长度会引入 z，分别计算对数校正只能把奇输入数差与总步数差联系起来，仍缺一个只依赖起点的界。

### Lean 目标 · `Conjectures.Collatz.EscapeForkUniform`

```lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let S : ℕ → ℕ → Prop := fun x n => ∀ i j : ℕ, i < j → j ≤ n → T^[i] x ≠ T^[j] x; let W : ℕ → ℕ → ℕ := fun x n => ((Finset.range n).filter (fun i => T^[i] x % 2 = 1)).card; let F : ℕ → ℕ → ℕ → ℕ → Prop := fun x y i j => 0 < i ∧ 0 < j ∧ S x i ∧ S y j ∧ T^[i] x = T^[j] y ∧ T^[i - 1] x ≠ T^[j - 1] y; let d : ℕ → ℕ → ℕ → ℕ → ℕ := fun x y i j => (W x i - W y j) + (W y j - W x i); ∃ D : ℕ, ∀ x y i j : ℕ, 0 < x → 0 < y → F x y i j → d x y i j ^ 20 ≤ D * max x y)
```
