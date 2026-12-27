# 五阶局部障碍的逐支撑定理

[三项例子](../Block/README.md) · [公开定理](../../../../RobustSPR/VariableLeading/Quintic.lean)

固定一次系数、其余区间均允许独立变化时，先构造同一个恰四次的实分子。配对在全体有限实频严格，平方频率四次项系数也严格正。对每个充分小的正数，添加这一数值乘五次单项式就得到原题解。公开名称为 `SPR.N5.Direct.fixedLinearProper`。`fixedLinear` 已由倒读的另一构造给同一前提下的零常数高端方向。

1. [Parameters](Parameters.lean)、[Shear](Shear.lean) 给变换后的形状与余隙。[Deficit](Deficit.lean)、[Costs](Costs.lean)、[Weights](Weights.lean) 控制插值修正。
2. [Shape](Shape.lean) 给最高项和末角各项的恒等式。末角不要求绝对值界。[Endpoint](Endpoint.lean) 证明插值权为二分之一时的两条估计。[Terminal](Terminal.lean) 在三个平方频率区间分别使用不同的界。
3. [Contacts](Contacts.lean) 核对三处切触。[LowPrices](LowPrices.lean)、[Bottom](Bottom.lean) 处理余下的物理角，一次项固定在这一步保留了正的补偿项。[Rectangle](Rectangle.lean) 得到全部正平方频率的严格性。
4. [Source](Source.lean)、[Embed](Embed.lean) 从真实系数端点取参数，证明严格包含。[Quartic](Quartic.lean) 写出五个系数，验证物理配对。[Positions](Positions.lean) 证明缺少严格四次分子必动 0、1、4，每个这样的支撑都能严格排除全部非零弱分子至四次。[Reverse](Reverse.lean) 给反序的 1、4、5 结论。

`quarticSupport` 和 `zeroSupport` 的量词都是指定支撑上存在某个箱。`required` 与 `required_high` 还各自处理只排除严格分子的更弱假设。
