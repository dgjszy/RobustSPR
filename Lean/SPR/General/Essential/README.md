# 恰好两份预选分子

主入口 [General.lean](../../../../RobustSPR/General.lean) 中 `SPR.General.Direct.essentialContacts` 与 `twoNumerators`。完整书面推导解释结论的量词和可选箱。

* 给定确实存在反例的支撑，能选一只临界箱，使紧化接触频率恰有 \(n+1\) 个，每组正权零关系都要用到每个频率。`essential_widths` 甚至能保留给定临界箱的全部宽度。
* 预先固定 \(0\le\theta<1\)，能选一只排除全部非零弱分子的有理箱和两个恰次有理分子。任一活动区间缩至原宽的 \(\theta\) 倍以内，整个子箱可用其中同一个分子覆盖全部有限实频。一个实分子不可能覆盖全部这些子箱。
* `Paired.necessary` 适用于任意分母子集。若子集失解，它在两个相对角的指定邻域内各有成员。相对半径为 \((1-\theta)/2\)，一件成员须在所有活动坐标同时靠近同一角。

## 阅读顺序

1. [Rank](Rank.lean)、[Nodes](Nodes.lean)、[Balance](Balance.lean)、[Hull](Hull.lean) 在非首一问题上证明行列式满射、核、两端的接触公式以及正权零关系的频率数下界。允许常数项或最高项在弱解中消失。
2. [Shifts](Shifts.lean)、[Interpolate](Interpolate.lean)、[Square](Square.lean) 给出切向恒等式的代数后果。补入一个接触行后，把有符号线性关系化为两组非负关系之差。一次因子约分后得到平方和。
3. [Nearest](Nearest.lean)、[Translation](Translation.lean)、[Limit](Limit.lean)、[Tangent](Tangent.lean) 构造实现上述恒等式的临界箱。只在平移参数空间内取最近点，无需可行集凸性或边界光滑性。
4. [Opposite](Opposite.lean)、[Pair](Pair.lean)、[Rational](Rational.lean)、[Two](Two.lean) 在正频角中找一对相对角。分别去掉一个邻域，严格分离对应的紧集。只扩大一个已活动的上端点，再同时有理化两只分子和原始端点。

本目录依赖的旧四区域论证见 [Cover](../Cover/README.md)。两份分子仅用于子箱，整箱失解依旧按同一个恰次实分子定义。
