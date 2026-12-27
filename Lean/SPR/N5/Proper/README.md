# 五阶常数固定与首项固定的统一构造

[公开定理](../../../../RobustSPR/VariableLeading/Quintic.lean) · [任意首项五阶](../Raw/README.md)

- [Physical](Physical.lean)、[Adjusted](Adjusted.lean) 从三处分隔频率各取两条轴的最坏符号。以中间点作两次根积反射，向下和向上各移动一个外侧点。该步骤不要求任何一项有正宽。
- [Data](Data.lean)、[Normalize](Normalize.lean)、[Inside](Inside.lean) 令两条轴各自除以正单位，第一接触移到 1，证明开矩形严格包含原箱非零频率的全部值。`Frame.P` 是讲义的偶轴乘 \(A/B\)。
- [Weights](Weights.lean) 给插值权的三个估计。[FirstCorner](FirstCorner.lean)、[Bottom](Bottom.lean)、[Top](Top.lean) 分别处理第一切触与另两个角。[LastBounds](LastBounds.lean)、[LastChange](LastChange.lean)、[LastCorner](LastCorner.lean) 对最后切触用两个仿射界控制二次商。
- [Rectangle](Rectangle.lean) 按分子两轴的符号取得最坏角。[Quartic](Quartic.lean) 写出物理系数，验证所有有限实频和无穷端首系数的严格号。分子比讲义的选取多一个公共正倍数 \(A\)。
- [Endpoints](Endpoints.lean) 调用[一般补次引理](../../General/Success/LeadingTerm.lean)。常数固定时可只补五次项。首项固定时可以先取零常数的恰五次分子，非零频率全严格，再统一补常数。两者最后都满足零频和恰五次的要求。
