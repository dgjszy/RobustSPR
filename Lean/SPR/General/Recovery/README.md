# 恢复独立端点与自由位置

[公开定理](../../../../RobustSPR/General.lean)

正首项的严格 Hurwitz 原箱，阶数至少二。读数指在给定正平方频率上通过的**全部**恰次分子。区分重建箱与检验单个候选。

* [Ray](Ray.lean)、[Sides](Sides.lean) 和 [Physical](Physical.lean) 把读数化成二维锥。稳定单件若两轴的交叉行列式恒零，互素性给出整体比例。
* [Region](Region.lean)、[Compare](Compare.lean)、[Endpoints](Endpoints.lean) 和 [Finite](Finite.lean) 在第一象限选 `n` 点，又在第二象限选一点，全部是有理平方频率。`sample` 确定箱至整体倍数，`exact_image` 对精确首一像给同一结论。
* [Facing](Facing.lean)、[Low](Low.lean) 和 [Slots](Slots.lean) 描述头 `n` 个低频读数留下的两个角比例，并证明它们保留全箱稳定。[Frozen](Frozen.lean) 和 [Classify](Classify.lean) 给出只用低频时的冻结位置充要条件。
* [Form](Form.lean)、[Threshold](Threshold.lean) 和 [Boundary](Boundary.lean) 对每个读数写出两条齐次约束及一个严格内部条件。[Null](Null.lean)、[Near](Near.lean) 和 [Lower](Lower.lean) 在 `2m < n + k` 时给任意近的同支撑反例。全宽箱精确需要 `n+1` 个读数。
