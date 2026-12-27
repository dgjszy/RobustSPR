# 冻结三个高次项的升阶判据

[公开声明](../../../../RobustSPR/General.lean)

令旧阶数为 \(n=m+1\)，区间首项 \(0<L<U\)，次首项上端 \(A\)。取 \(P=A/(LU),R_0=P(L+U)\)。高三阶分母在原式后加 \(\epsilon R s^{n+1}+\epsilon s^{n+2}+\epsilon^2P s^{n+3}\)。Lean 在取极限时用 \(\epsilon=e^2\)。

* [Rows](Rows.lean)、[Source](Source.lean) 和 [Parameters](Parameters.lean) 定义系数及物理箱。`scale` 是 \(P\)，`rate` 是 \(R_0\)。[Escape](Escape.lean)、[Gap](Gap.lean) 和 [Stable](Stable.lean) 在 \(R>R_0\) 时排除所有闭右半平面根。
* [Candidate](Candidate.lean)、[Scale](Scale.lean)、[Values](Values.lean)、[Tests](Tests.lean) 和 [Transport](Transport.lean) 把两个尺度精确接到物理配对。[Contact](Contact.lean) 证明两个双根恒等式。[Limit](Limit.lean) 定义 `Direction`，并证明归一化没有失去非零性。[Transfer](Transfer.lean) 和 [Positions](Positions.lean) 给三项升阶的排除方向。
* [Positive](Positive.lean) 分解两件极端角的平方。[Matching](Matching.lean) 定义 `Strict`，并从给定方向算出分子最后两项。[Plane](Plane.lean)、[Surface](Surface.lean)、[Bounded](Bounded.lean) 和 [Join](Join.lean) 给统一的恰次分子。
* [Outer](Outer.lean) 只扩原有位置并降低 `rate`。[Reciprocal](Reciprocal.lean) 和 [Slope](Slope.lean) 处理最高两项，含已降次数。[Adjustment](Adjustment.lean) 和 [Improve](Improve.lean) 同时修正两端。[Classify](Classify.lean) 给指定支撑上的充要条件和奇阶推论。

公开定理为 `threeFrozen`、`quarticCriterion` 和 `oddSlope`。若 `Strict` 失败，结论是同支撑的高三阶首一反例存在。若 `Direction` 失败，则原模板即适用。单箱在两个条件之间的等号情形尚未归类。
