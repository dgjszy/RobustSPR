# 固定四次系数的五阶箱

[固定常数的构造](../Proper/README.md) · [公开定理](../../../../RobustSPR/VariableLeading/Quintic.lean)

- [Domain](Domain.lean) 给出第一根归一后的参数区间。[CorrectionBounds](CorrectionBounds.lean) 和 [Payments](Payments.lean) 控制插值参数与修正量。
- [Quotients](Quotients.lean) 检查两个切触角的二次商。[Compensation](Compensation.lean) 保留原物理坐标的非负补偿项。[PhysicalCorner](PhysicalCorner.lean) 完成最后切触角的估计。[Interior](Interior.lean) 在严格内点恢复严格正性。
- [Shear](Shear.lean)、[Source](Source.lean) 从物理分隔点构造奇轴变换。[Embed](Embed.lean) 证明原箱在所有正频率严格内含。
- [Realization](Realization.lean) 回到真实系数，核验同一四次分子的零频、所有有限正负频率和无穷端的首项。[Consequences](Consequences.lean) 揭示对称的固定一次项条件。前者统一补五次项，后者统一补常数，均得到恰五次分子。
