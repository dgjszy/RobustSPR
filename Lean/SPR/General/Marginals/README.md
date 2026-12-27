# 首一化后独立边际与首项比值

[公开定理](../../../../RobustSPR/General.lean) · [公理审计](../../../../Audit.lean)

设原箱全部系数严格正，记 `K.envelope` 为首一化后各低位投影的独立直积，`K.spread` 为首项上、下端之比。

- [Envelope](Envelope.lean) 证明投影的上下端都取到。给首项上端与全部低位下端同时乘一个因子，投影不动。
- [Spread](Spread.lean) 用边际和比值恢复归一化像，给比值增大时的包含关系。
- [Recovery](Recovery.lean) 只要两箱各有任一低位冻结，相同的边际就决定相同的归一化像、自由位置、稳定性和可解性。
- [Strict](Strict.lean) 证明临界箱调整比值后四个角在非零频率有严格余量，再修正两端。
- [Variation](Variation.lean) 在临界点附近同时改变区间和公共因子。两个开集分别是严格成功、排除全部非零弱解。
- [Examples](Examples.lean) 定义 `RawBox.Opposite`。它要求同阶、每个原区间真宽、两箱都稳定、边际相同、比值较小者排除全部非零弱解、较大者有严格恰次分子。其存在性等价于一般原箱命题失效。额外要求共同独立包络稳定，则等价于首一命题失效。
- [Threshold](Threshold.lean) 在这两箱之间取临界比值，刻画同边际的全部稳定输入，包含可能在上限冻结的低位。

证明以 [Projective](../Projective.lean) 的精确首一化和 [Witness](../Witness/README.md) 的单端点分析为基础，所有次数和分子量词沿用原题。

## 计数固定或支撑固定

[Counting](Counting.lean) 定义 `K.active` 和 `K.Ambiguous J`。后者只要求同边际、稳定、前者失解与后者成功，允许退化。[Pinch](Pinch.lean) 从首一失败构造恰好交换一个低位与首项的两只箱，边际严格一致，恰各有 \(n\) 项自由。[Classification](Classification.lean) 证明给定自由数时只可能在 \(n,n+1\) 两个数值出现歧义，分别等价于 \(\neg P_n,\neg V_n\)。支撑也相同时只剩全宽。
