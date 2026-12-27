# 指定位置的两轴判据

原问题仍为一个恰 \(n\) 次的实分子，对全体独立系数成员及每个有限实频率严格成立。`RawFailsAt S` 表示有一只全箱稳定、恰在 \(S\) 活动的失败箱。允许首项在 \(S\) 内。正向箱与任意实端点的切换见 [Signed](../Signed/README.md)。

对 \(n\ge2\) 有两个精确结论。

* `SPR.General.Direct.strictGrid` 对具体原箱刻画“全箱稳定且排除所有非零弱分子”。与普通无解的区别见 [Witness](../Witness/README.md)。
* `SPR.General.Direct.positionCriterion` 对 `RawFailsAt S` 消去全部端点。只需存在 \(n-2\) 个严格递增的正有理分隔点、至多 \(n+1\) 个正有理平方频率和相应的正有理权重，使偶、奇两组位置都满足 `Hits`。在这两组问题中数据必须完全相同。

## 按证明阅读

1. [Axis](Axis.lean) 写出线性不等式。[Blocking](Blocking.lean) 对可选轴值取最小，分离出下端点和半宽的系数。[Boxes](Boxes.lean) 允许用有理乘子对任意实端点给必要条件。
2. [Cone](Cone.lean)、[Alternative](Alternative.lean) 用有限维分离给出逆命题。严格余量允许同时加入所有正下端点以及所选正半宽。[Positions](Positions.lean) 合并两轴。对每一组下端点成本非负的非零非负乘子，`Hits` 要求支撑至少包含一个半宽成本为负的位置。
3. [Bands](Bands.lean) 在原箱中同时实现任意一对允许的轴值。[Columns](Columns.lean) 与实际实部清分母的列逐一相等。
4. [Factors](Factors.lean) 保持非首一幅度。[Cuts](Cuts.lean) 在四个极角间交叉比较根，取公共有理分隔点。[Intervals](Intervals.lean) 和 [Stability](Stability.lean) 从给定符号恢复所有成员的严格交错与 Hurwitz 性。
5. [Exact](Exact.lean) 接回全量词。对固定测试数据，只要有最小位置集，`Least.classify` 就确证其所有超集和仅这些超集可以实现。

## 固定数据的精确最小位置集

[九阶](../../N9/Split/Least.lean)、[十阶](../../N10/Split/Least.lean)、[十一阶](../../N11/Split/Least.lean) 分别为 \(0,1,4,5,8,9\)，\(0,1,4,5,8\)，\(2,5,6,9\)。每条逐位排除都允许其他位置完全自由调整，还允许取弱不等式。正面使用静态有理端点和真实极角。`decide +kernel` 验证全部有限算式。

`SPR.General.Direct.fixedGridPositions` 保留具体数据。去掉这项限制后的最低自由数尚未确定。
