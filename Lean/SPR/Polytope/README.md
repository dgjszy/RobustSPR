# 有限顶点稳定多面体的三个分子次数：完整分类

公开入口：`SPR.Polytope.Direct.classification`（`RobustSPR/Polytope.lean`）。
库入口：`Classification.lean` 的 `classification_table`、
`requested_degree_classification` 及三个单列 `*_classification`。

令 `U(n,m,k) = Universal n m k`。对每个 `n≥1` 和自然数 `m`：

```text
U(n,m,n−1) ↔ n≤2 ∨ m≤2
U(n,m,n)   ↔ n≤2 ∨ m≤2
U(n,m,n+1) ↔ n≤2 ∨ m≤2 ∨ (n=3 ∧ m=3).
```

| 原分母阶数 n | 顶点数上界 m | 实际 n−1 次 | 实际 n 次 | 实际 n+1 次 |
|---|---|---|---|---|
| 1、2 | 任意有限 m | 保证存在 | 保证存在 | 保证存在 |
| 任意 n≥1 | m≤2 | 保证存在 | 保证存在 | 保证存在 |
| 3 | 3 | 不保证 | 不保证 | 保证存在 |
| 3 | m≥4 | 不保证 | 不保证 | 不保证 |
| n≥4 | m≥3 | 不保证 | 不保证 | 不保证 |

“不保证”表示存在一个满足所有假设的反例；不表示该格的每个族均不可综合。
`m=0` 时不存在非空的输入族，三个全称命题按定义真；实际应用可取 `m≥1`。

## 精确量词

定义在 `Common/Definitions.lean`。输入为非空有限族 `a : Fin r → ℝ[X]`，
`r≤m`，每项首一、实际次数 `n`，整个闭凸包严格 Hurwitz。
允许重复点、单点/线段退化及高维多面体。存在量词只选择一次实多项式 `B`，
要求 `B.natDegree=k`，随后对所有闭单纯形权重和全部 `ω : ℝ` 断言
`Re(B(iω)/a(iω))>0`。零频包含在内；没有把分母乘共同因子，没有要求
分子 Hurwitz、系数全正或某个首项符号，也不把无穷频严格性加入目标。

## 证明地图

- `Common/FirstOrder.lean`、`SecondOrder.lean`：任意有限顶点族的低阶正结论。
- `DegreeLift/`：任意正阶线段的实际 `n−1`、`n+1` 次；同阶使用
  `Common/SegmentExistence.lean`。包括重合端点和 `n=1`。
- `CubicTriangle/`：严格稳定三阶三角形排除全部次数至多三的共同分子。
- `CubicSynthesis/`：任意稳定三阶三角形的实际四次存在性；完整临界接触
  严格化、同伦、次数提升和全凸包桥接均为 Lean 证明。
- `CubicFourVertices/`：三阶四顶点族排除完整次数至多四空间。
- `QuarticTriangle/`：显式四阶非退化三角形排除完整次数至多五空间。
- `Common/WeakSeed*.lean`、`Transfer/`：同一非零归一化极限、全部联合
  二次因子消去、奇偶构造及严格稳定近似，得到每个 `n≥4` 的三顶点反例，
  排除所有次数至多 `n+1` 的分子。构造保持非退化，另有对应辅助定理。
- `Common/NecessaryClassification.lean`、`Classification.lean`：完整 iff 组装。

一般阶反例和三阶四顶点反例的最终参数为某个存在的正实数；公开定理没有
承诺一个固定有理参数或数值阈值。此分类限于这三个分子实际次数和原分母，
其他分子次数与共同稳定分母因子超出此表的范围。独立区间箱的阶数分类见[主定理](../../../Main.lean)。

## 内核验收

正式构建为仓库根目录的 `lake build`，不需要 Python 或外部数学求解器。
`Audit.lean` 导入公开入口，检查根声明并遍历所有导入的 SPR 公开和私有定理；
仅允许 `propext`、`Classical.choice`、`Quot.sound`。
