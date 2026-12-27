# 九阶双尺度的位置分类

公开入口 [Nonic.lean](../../../../RobustSPR/VariableLeading/Nonic.lean) 的 `SPR.N9.Direct.separatedPositions` 与 `separatedSuccess`。

模板由十个正闭区间给出，首六个、末六个均须各自构成严格稳定五阶箱。保持模板不变，仅将最后四个系数乘上 \(h,h,h^2,h^2\)。能有任意小正 \(h\) 使九阶原题失解的支撑恰为包含 \(0,1,4,5,8,9\) 的集合。这类构造已经给出六项反例的最小数和唯一最小位置。一般九阶还没有这个下界。

| 证明步骤 | 入口 |
|---|---|
| 物理箱、支撑、原频率配对 | [Family](Family.lean)、[Rows](Rows.lean)、[Missing](Missing.lean) |
| 七个分隔点，覆盖全部退化情形 | [Transport](Transport.lean)、[Test](Test.lean)、[Seven](Seven.lean)、[Stable](Stable.lean) |
| 同一接合系数，双频段紧化 | [Selection](Selection.lean)、[Square](Square.lean)、[Surface](Surface.lean)、[Sides](Sides.lean)、[Junction](Junction.lean) |
| 严格合成和倒频 | [Positive](Positive.lean)、[Mirror](Mirror.lean)、[Missing](Missing.lean) |
| 任意符号的非零弱分子排除 | [Balance](Balance.lean)、[Limit](Limit.lean)、[Negative](Negative.lean) |
| 整数模板和所有位置超集 | [Template](Template.lean)、[Certificate](Certificate.lean)、[Outer](Outer.lean)、[Sandwich](Sandwich.lean)、[Classification](Classification.lean) |

`Recurs` 固定模板再量化任意小尺度，`Persists` 强化为全部充分小尺度的严格弱分子排除。选择出的分子在相应尺度内对整个箱和所有有限实频相同。可与[单个显式有限尺度](../FreeLeading/README.md)对照。
