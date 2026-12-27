# 任意阶稳定线段的公共 SPR 综合

两个端点共享同一个凸组合参数。证明采用正多项式比值插值与消元。

目标公开声明为 `SPR.Segment.Direct.robustSPR`（`RobustSPR/Segment.lean`）；精确命题
`SPR.Segment.RobustSPRStatement` 位于 `Definitions.lean`。它对每个自然数 `n ≥ 1`、
任意两个实系数首一 `n` 次多项式，在全闭线段严格 Hurwitz 的假设下，给出同一个
实际次数恰为 `n` 的实多项式分子，使线段每个分母在每个实频率上严格正实。

## 阅读顺序与来源对应

| 来源步骤 | 模块 | 证明内容 |
|---|---|---|
| 定义与端点推广 | `Definitions` | 复求值、实配对、完整命题、配对对分母的仿射性 |
| §2 次数计数 | `SignCounting`, `DualObstruction` | 零节点成本一次、内部节点成本两次；排除非零分离向量 |
| §2 凸分离 | `PositiveCone`, `PositiveInterpolation`, `FiniteInterpolation` | 非负锥、非空内域、任意正比值的半轴全局正插值 |
| §3 奇交叉多项式 | `Elimination`, `OddCross`, `CrossingRatios` | 非零、奇性、实频率表示、交叉点正比值 |
| §3 重根与整除 | `OddRootFactorization`, `QuadraticDivisibility`, `CrossingProduct` | 全重数实根分解；非负余因子；简单交叉因子整除及精确次数 |
| §3 弱分子 | `FrequencyIdentities`, `WeakSynthesis` | 一个非零低次分子、两端非负配对及消元恒等式 |
| §4 统一平移 | `UniformMargin`, `Shift` | Cauchy 根界、紧根图、统一 Hurwitz 裕量及平移方向 |
| §4 内部严格正性 | `RationalDecay`, `Boundedness`, `HalfPlane`, `RationalStrict` | 真有理商衰减；半平面最大值原理与非零性 |
| §5 恰同阶 | `RationalLimit`, `Perturbation`, `DegreeRaising` | 最高次项的商趋于 1；同一小扰动同时保留两端严格正性 |
| 完整组装 | `Synthesis` | 重合端点、全频率、全线段、任意正阶数 |

插值实现使用非负锥的内域，避免引入半轴紧化；所得见证保证次数至多 `r` 与全半轴
严格正性，最终构造不依赖插值多项式恰 `r` 次。分析实现通过 `exp(-F)` 将实部的
最小值论证转成 mathlib 的半平面 Phragmén–Lindelöf 与强最大值原理。

所有数学构造是静态 Lean 源码；正式构建不需要 Python、外部证书或求解器。
