# 指定因子与单个实极点

[公开定理与量词](../../../../RobustSPR/General.lean)

原始分母来自独立箱 `K`，给全部分母同乘固定实 Hurwitz 多项式时保留相关性。`Works K r f` 要求恰 \(n+1\) 次的同一个 \(f\) 对所有 \((s+r)a\) 和全部有限实频率严格，`domain K` 是存在这种 \(f\) 的正参数集。公开定理见 [General.lean](../../../../RobustSPR/General.lean)。

1. [Linear](Linear.lean) 与 [Residue](Residue.lean) 从两个方向构造解，用极点处的取值消去一次因子。
2. [Degree](Degree.lean)、[Positive](Positive.lean) 在闭右半面取极限并截断次数。[Dilation](Dilation.lean)、[Escape](Escape.lean)、[Reverse](Reverse.lean) 同步处理伸缩、紧性、倒序。
3. [Inside](Inside.lean)、[Shape](Shape.lean)、[Signs](Signs.lean)、[Comparison](Comparison.lean) 给出偶阶同相对宽度的正反实例，允许负首项因子。[Criterion](Criterion.lean) 对应 `prescribedPole`、`signedPole`、`poleCount`。`factorComparison` 在主入口同时调用 [FixedFactor](../FixedFactor/README.md) 的有限分子表。
4. [Interval](Interval.lean)、[Orientation](Orientation.lean) 以正组合和连续性证明单箱开区间与统一取值符号。[Tails](Tails.lean)、[Ends](Ends.lean) 刻画区间的两端。
5. [Adaptive](Adaptive.lean)、[Slope](Slope.lean)、[Parity](Parity.lean) 实现内部相邻对的适配极点、负轴导数符号与位置奇偶判据。`adjacentPole` 并未断言有内部相邻对反例。
