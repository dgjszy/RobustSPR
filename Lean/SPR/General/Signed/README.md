# 任意实端点与正首项约定

[Box](Box.lean) 的 `RealBox n` 只要求每个下端不大于上端。成员先按次数至多 \(n\) 和 \(n+1\) 个独立系数区间确定。`Stable` 另外要求**每个**成员 \(a_n\ne0\) 且严格 Hurwitz，这也排除零阶零多项式。所以首项区间穿越或触及零的情形没有被预先筛掉。

[Equivalence](Equivalence.lean) 的 `Stable.normalize` 先确定整箱共用的符号。正向后取下端点的稳定多项式，所有系数必严格正。负向时整箱先变为 \([-u_i,-\ell_i]\)，分子同时整体变号，所有幂的活动状态都不变。与[精确首一像](../Projective.lean)合并，给出同一分子的逐频充要条件。公开入口 `SPR.General.Direct.realEndpoints` 同时处理全称定理和逐个支撑上的反例存在性。
