# 复用首轮 Collatz 证明

已知题号时，先在 [index.json](index.json) 查看完整 Lean 类型和原证明位置。想把几个结论接起来，可从 [Reuse.lean](Reuse.lean) 的 5 个短引理入手。这里的 78 个模块来自[研究台](https://www.goldbach.tech/problems/collatz/?lang=zh)在 2026-12-25 的公开快照，限于首轮方案中的已证条目。

## 先查一个结论

以下命令在本目录运行，使用 Python 3.10 或以上版本及标准库。Windows 可把 `python` 换成 `py -3.11 -X utf8`。脚本仅读取本地文件。

```sh
python lookup.py L-collatz-return-layer --statement
python lookup.py ReturnLayer EscapeTail
python lookup.py ReturnDouble --lean-root /path/to/goldbach-proofs/lean
```

第 1 条打印题号、源码位置及类型，供阅读。第 2 条只输出可放在 Lean 文件开头的两行 `import`。第 3 条检查 `ReturnDouble` 和它实际导入的 5 个同批模块，再输出所请求的导入行。若文件缺失或 SHA-256 不符，命令会报错并以状态码 1 退出。哈希按文件原始字节计算，检出时自动转换行尾也会引起差异。

## 取用哪个引理

[示例文件](Reuse.lean) 的命名空间为 `CollatzReuse`。快捷步 `T` 遇偶数减半，遇奇数取 (3x+1)/2。`R n x` 从 x 出发走 n 个快捷步，`K n x` 统计前 n 个输入中的奇数，时间范围为 [0,n)。`strip n` 是半开整数区间 [2ⁿ,2ⁿ⁺¹)。

|想证明的事|示例引理|调用的上游定理|要保留的条件|
|---|---|---|---|
|两个目标的前驱集不相交|`disjoint_basins`|[BasinTimeOrder](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/125cee62b7a526052283fb47d7729e8fd3586486/lean/Conjectures/Collatz/BasinTimeOrder.lean#L5)|两目标沿正向轨道互不可达，访问允许第 0 步|
|按奇输入数分层，估计尾部总量|`layer_tail`|[ReturnLayer](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/125cee62b7a526052283fb47d7729e8fd3586486/lean/Conjectures/Collatz/ReturnLayer.lean#L115)、[EscapeTail](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/125cee62b7a526052283fb47d7729e8fd3586486/lean/Conjectures/Collatz/EscapeTail.lean#L4)|完整的 `strip n`，11n ≤ 20t，t ≤ n|
|由一个起点得到同终点起点数的双向误差界|`fibre_bound`|[ReturnBand](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/125cee62b7a526052283fb47d7729e8fd3586486/lean/Conjectures/Collatz/ReturnBand.lean#L118)、[ReturnError](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/125cee62b7a526052283fb47d7729e8fd3586486/lean/Conjectures/Collatz/ReturnError.lean#L974)|起点属于 `strip n`，且 `K n x` 为正|
|从正返回时间 A 约束奇输入数|`return_window`|[PeakLength](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/125cee62b7a526052283fb47d7729e8fd3586486/lean/Conjectures/Collatz/PeakLength.lean#L3)、[PeakHarmonic](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/125cee62b7a526052283fb47d7729e8fd3586486/lean/Conjectures/Collatz/PeakHarmonic.lean#L154)|x ≥ 1，A > 0，`R A x = x`。允许非最小周期|
|从奇点模 8 读取超额除法次数是否为正|`positive_excess_iff`|[ArcModEight](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/125cee62b7a526052283fb47d7729e8fd3586486/lean/Conjectures/Collatz/ArcModEight.lean#L3)|端点 x、y 均奇，a > 0，2ᵃy = 3x+1|

### 两个容易错的接口

**层数和终点数。** 取 n=3，起点依次为 8 到 15。相应奇输入数为 0、2、1、2、1、1、2、3，终点依次为 1、11、4、13、5、5、17、53。第 1 层有 3 个起点，终点 5 却只有 2 个原像。`layer_tail` 逐层使用 `ReturnLayer` 把基数化为二项式系数，再应用 `EscapeTail`。`fibre_bound` 则先由 `ReturnBand` 排除零层分支，导出终点范围和模 3 条件，再把这些条件传给 `ReturnError`。第 0 层起点 8 不满足后一个引理的假设。

**返回和首次返回。** 从 1 出发，4 步后再次到达 1，奇输入数为 2。`return_window` 给出 (ln 3 / ln 2)·2 < 4 ≤ 2·2。这里 4 不是最小周期。需要周期内各点互异的后续论证要另取最小正周期。

## 运行完整示例

使用[固定提交](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/125cee62b7a526052283fb47d7729e8fd3586486/lean)的 Lean 工程，按其 [lean-toolchain](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/125cee62b7a526052283fb47d7729e8fd3586486/lean/lean-toolchain) 和 [lakefile.toml](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/125cee62b7a526052283fb47d7729e8fd3586486/lean/lakefile.toml) 准备 Lean 4.36.0 及配套 Mathlib。在上游工程的 `lean/` 目录执行，路径换成此复用包所在位置。

```sh
python /path/to/reuse/lookup.py --demo --lean-root .
lake build Conjectures.Collatz.BasinTimeOrder Conjectures.Collatz.EscapeTail Conjectures.Collatz.PeakLength Conjectures.Collatz.PeakHarmonic Conjectures.Collatz.ReturnBand Conjectures.Collatz.ReturnError Conjectures.Collatz.ReturnLayer Conjectures.Collatz.ArcModEight
lake env lean /path/to/reuse/Reuse.lean
```

如只想检查 78 份源文件，把首条命令的 `--demo` 改成 `--all`。检验脚本只比对索引收录的 Lean 源文件，未检查 Mathlib 或编译缓存。将示例改用于平台任务时，按任务当时允许的导入项和冻结题面核对。示例中的定义和小引理属于本地文件。

## 索引及核验范围

- 以题号为键。`module` 是要导入的模块，`theorem` 是调用名，`url` 指向固定版本的定理声明，`raw_url` 指向完整源文件。`statement` 和 `plain_statement` 分别给出 Lean 类型和双语题面。`role` 记录原任务类别，使用时仍需逐项核对量词和前提。
- `proof_imports` 只列源码中直接导入的其他 `Conjectures` 模块。7 份证明有这样的导入，例如 [PeakWitnesses](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/125cee62b7a526052283fb47d7729e8fd3586486/lean/Conjectures/Collatz/PeakWitnesses.lean#L135) 导入 [PeakAscent](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/125cee62b7a526052283fb47d7729e8fd3586486/lean/Conjectures/Collatz/PeakAscent.lean#L11) 和 [PeakLow](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/125cee62b7a526052283fb47d7729e8fd3586486/lean/Conjectures/Collatz/PeakLow.lean#L154)，而 [PeakAscent](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/125cee62b7a526052283fb47d7729e8fd3586486/lean/Conjectures/Collatz/PeakAscent.lean#L11) 又导入 [PeakSuffix](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/125cee62b7a526052283fb47d7729e8fd3586486/lean/Conjectures/Collatz/PeakSuffix.lean#L64) 和 [PeakLog](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/125cee62b7a526052283fb47d7729e8fd3586486/lean/Conjectures/Collatz/PeakLog.lean#L80)。查证间接依赖可以运行 `python lookup.py PeakWitnesses --lean-root /path/to/goldbach-proofs/lean`。
- 78 项按路线分为返回计数 19、奇点弧 17、峰值 16、前驱盆地 14、逃逸 11、总归约 1。条件定理保留所有假设。例如 [SpineClose](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/125cee62b7a526052283fb47d7729e8fd3586486/lean/Conjectures/Collatz/SpineClose.lean#L5) 使用每条正轨道都有重复时刻、没有大于 2 的周期点两个前提。该定理本身未解决这两个前提。
- 逐项核对研究台任务状态、声明名、类型、`statement_sha256` 及源文件 `sha256`。类型比较允许外围括号与其外侧空白。源文件 SHA-256 同时匹配研究台记录与[平台导入清单](https://www.goldbach.tech/verified-imports.json)。本次清单响应时间为 2026-12-25 17:50:14 UTC，解压后文件 SHA-256 为 `3680746db0090b4273556ac4369fa12d8a3cd9c6d89a64175c0d2187bf2b51dc`。在线清单后续可能更新。
- 本地使用 Lean 4.36.0 和配套 Mathlib 重新编译了示例所用的 8 份原始证明，并编译通过了 `Reuse.lean` 的 5 个引理。上游源码有 42 条弃用或未显式引用变量的警告，示例没有警告。5 个引理的 `#print axioms` 输出均仅含 `propext`、`Classical.choice`、`Quot.sound`。其余 70 份只核对了源码、声明和平台记录。上面的 Lake 命令供复现，本地验证直接调用 Lean。

题面和声明来源为[公开研究台](https://www.goldbach.tech/problems/collatz/)及 [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/125cee62b7a526052283fb47d7729e8fd3586486) 社区贡献者。每条记录保留固定源码链接。本包新增索引、查询脚本及调用示例，未收录上游证明正文。保留上游 [Apache License 2.0](LICENSE)。

**English.** Look up a task ID in `index.json` or run `python lookup.py ReturnLayer --statement`. The five adapters in `Reuse.lean` use eight upstream modules. To check source hashes, pass `--lean-root` pointing to the directory containing `Conjectures/`. Conditional results keep their original hypotheses.
