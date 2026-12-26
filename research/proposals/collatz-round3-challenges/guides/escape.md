# Collatz · escape

[补卷索引](../README.md) · [第三辑普通题](https://github.com/Esythium/goldbach-proofs/tree/d85e26421826c4ab355f571fb1e00c24cccb9165/research/proposals/collatz-round3)

## escape-floor-span

**挑战 · 开放** · `L-collatz-escape-floor-span`

### 一端最低且两端相近的简单段是否有统一时长界

开放问题，真值未知。正整数上的快捷步 T 把偶数减半，把奇数 y 变为 (3y+1)/2。任取正整数 x 和非负整数 n，令 xᵢ=Tⁱx，m=min(x,xₙ)，M=max(x,xₙ)。仅考虑 x₀ 至 xₙ 两两不同、每项均不低于 m、并有 M≤4m 的段。是否存在一个适用于所有这些 x 和 n 的非负整数 C，使 n²⁰≤CM？最低点允许在任一端，中间高度不设上限。

Open problem, not known to be true. On positive integers T halves even inputs and sends odd y to (3y+1)/2. For any positive integer x and nonnegative integer n set xᵢ=Tⁱx, m=min(x,xₙ) and M=max(x,xₙ). Consider only segments whose terms from time 0 through n are pairwise distinct and all at least m, with M≤4m. Is there one nonnegative integer C such that n²⁰≤CM for all these x and n? Either endpoint can be the minimum and there is no ceiling on interior heights.

### 研究提示

开放，真值未知。可先按最低端的方向分组，用 peak-log 的乘积校正检查两端接近时允许的奇步数，再查高峰前后能否同时保持整数。窗口访问上界不计两次低访之间的时间。高起点整块已有大量合格段，不能按奇偶字一概排除。起点 1 至 65536 中，60975 用 162 步到 16129，只限制 C 的下界。正解须给出统一 C，经分段引理可控制任意简单段，再配合 DK⁵(A ln 2−K ln 3)≥1 的正差下界可推 F₃。反解须使 n²⁰/M 无界，只会否定这条路线，未必否定 F₃。只控制一种方向或限制中间峰值仍缺原题全称界。

Open and not known to be true. Split by which endpoint is lower. Use the product correction from peak-log to constrain odd counts for nearby endpoints, then test integrality on both sides of a high excursion. Window counts miss the intervening time, and many words survive on high blocks. Among starts 1 through 65536, the segment from 60975 to 16129 in 162 steps only gives a lower bound on C. A uniform C would control arbitrary simple segments by the splitting lemma and, with DK⁵(A ln 2−K ln 3)≥1 for every positive gap and a fixed positive D, imply F₃ by the cycle bridge. Unbounded n²⁰/M would refute this route without necessarily refuting F₃. A single orientation or a ceiling on interior peaks leaves the general case open.

对 x=1 至 65536 逐条计算到首次重复之前，在每条轨道上记录迄今最小值，与两端最小值相等且大端至多四倍小端就保留。共计 278160 条正长段，最大的 n²⁰/M 为 162²⁰/60975，起点 60975，末点 16129。可逐步按 T 重算，达到重复后再延长必失去互异。固定 M 时只有有限多起点和末点，同一起点的简单前缀最多访问每个末点一次，所以反例必须让 M 和比值同时无界。高整块构造有 n 不断增长，却有 n²⁰/M≤n¹⁹/2^(n+1)，趋于零。现有访问计数容许两个低点之间夹任意长的高段。若证明 H(C)，分段推论会使一条无重复轨道在 n²⁰>64²⁰Cx₀ 时逐点满足 n²⁰≤64²⁰Cxₙ。它仍允许快速逃逸。另有完整周期桥，需明确的单侧对数下界。

### Lean 目标 · `Conjectures.Collatz.EscapeFloorSpan`

```lean
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let S : ℕ → ℕ → Prop := fun x n => ∀ i j : ℕ, i < j → j ≤ n → T^[i] x ≠ T^[j] x; let R : ℕ → ℕ → Prop := fun x n => S x n ∧ max x (T^[n] x) ≤ 4 * min x (T^[n] x) ∧ (∀ i : ℕ, i ≤ n → min x (T^[n] x) ≤ T^[i] x); let H : ℕ → Prop := fun C => ∀ x n : ℕ, 0 < x → R x n → n ^ 20 ≤ C * max x (T^[n] x); ∃ C : ℕ, H C)
```
