# 一般阶全方向 SPR/Hurwitz 半径下界

公开定理是 [`SPR.General.Direct.uniformHurwitzRadiusBound`](../../../../RobustSPR/General.lean)。
对实首一严格 Hurwitz 的中心，在选择方向之前构造一个首一同阶分子。结论覆盖闭半径
`100 / 749`、退化坐标和全部有限实频率。

| Lean 模块 | 内容 |
| --- | --- |
| [Definitions.lean](Definitions.lean)、[Radii.lean](Radii.lean)、[LowOrders.lean](LowOrders.lean) | 普通独立闭箱、稳定半径的实上确界及一、二阶分子 |
| [RationalTestData.lean](RationalTestData.lean)、[BernsteinData.lean](BernsteinData.lean)、[RationalTest.lean](RationalTest.lean) | 四个固定有理多项式的静态 Bernstein 证书，以及有严格余量的三角界 |
| [RegularizedTransfer.lean](RegularizedTransfer.lean)、[SignedLog.lean](SignedLog.lean)、[TraceLog.lean](TraceLog.lean)、[TraceBound.lean](TraceBound.lean) | G103、G150 的三个 Pick 分量和有向积分。通过圆周平均与正密度实现测试转移 |
| [ReflectionSlope.lean](ReflectionSlope.lean)、[AxisEndpointBudgets.lean](AxisEndpointBudgets.lean) | G101、G97、G102 的实际留数和四对普通箱端商，界可到达稳定半径的上确界 |
| [AxisMoments.lean](AxisMoments.lean)、[PairingBudget.lean](PairingBudget.lean) | G148 的倒数矩和四分之九的费用，结合 G151 的严格余量 |
| [PivotWeights.lean](PivotWeights.lean)、[PivotBlocks.lean](PivotBlocks.lean)、[CenterNumerator.lean](CenterNumerator.lean) | G39、G104 的相邻根间临界点、反射极点消去与首、常项验证 |
| [Synthesis.lean](Synthesis.lean) | 双枢轴分子、首一归一、零频及全部非零实频的原比值 |

使用锁定的 Lean 和 mathlib 执行 `lake build`。默认目标覆盖所有上述模块和
[`Audit.lean`](../../../../Audit.lean)，后者打印公开定理的陈述与传递公理，并核验所有
导入的 SPR 定理。
