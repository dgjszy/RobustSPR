# 首一九阶鲁棒 SPR 定理

原命题为 [SPR.General.P 9](../General/Boxes.lean)。九个非首项系数各在独立闭区间内，
允许任意区间退化。全箱严格 Hurwitz 时，要求同一恰九次实分子对所有成员及所有
有限实频率严格正实，包括零与负频。零频迫使常数项为正。

## 正式结论

[公开入口](../../../RobustSPR/N9.lean)中的 `SPR.N9.robustSPRExact` 对每个满足假设的箱先给出一个
分子，再对任意成员和任意实频率断言严格正实。它同时给出首常系数乘积非零。
`SPR.N9.robustSPR` 给出统一表述 `SPR.General.P 9`。
`SPR.General.Direct.orderClassification` 给出首一箱与变首项箱的精确阶数阈值。

## 从最后五项回读证明

* `synthesisIffThreeFamilies` 把含首常非零的原命题与排除三个族等同。
  [WindowProof](WindowProof/Close.lean) 排除最后的九阶正则词。
  [SingleLate](SingleLate/Close.lean) 排除一对单端词。
* [FreePin](FreePin/Extract.lean) 由剩下的零端和无穷端分别提取实际数据。
  [单位图](FreeUnit/Chart.lean) 用第一正点作原点、第五点的距离作单位。
  [末段约束](FreeLine/Tilt.lean) 保留同一条修正割线。
* [有限覆盖](FreeCalc/Cover.lean) 由内核检查静态分割。每段只提供二分方向，
  每个叶子的运算都在 Lean 内进行。[有向舍入](FreeBounds/State.lean)、
  [双轴](FreeCells/Fourth.lean)、[联合估价](FreeRates/Fifth.lean)、
  [倾角](FreeGradient/Tilt.lean)、[费用](FreeFees/Seventh.lean)
  和[更新](FreeReturn/Update.lean)保证每轮保留同一实点。
* [迭代归纳](FreeEndgame/Iterate.lean) 和[两个方向的排除](FreeEndgame/Exclude.lean)
  给出 `FreeEndgame.no_actual`，用 `synthesisIffFree` 直接得到主定理。
  另有[空表验算](FreeEndgame/Inventory.lean)。
