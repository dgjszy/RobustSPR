# 任意活动坐标内缩时的四个预选分子

公开入口为 `SPR.General.Direct.fourNumerators`。

1. [Geometry](Geometry.lean) 以奇偶和符号定义四个紧集。`Narrow K J θ` 允许 \(J\) 中任一原活动位置保留原宽的至多 \(\theta\) 倍。`Narrow.one_label` 先为整个子箱选定标签。
2. [Patch](Patch.lean) 在临界箱上用同一奇偶面修正一整个紧集上的所有接触。依赖 [Faces](../Witness/Faces.lean) 的 `contact_face` 和 [RawRows](../Success/RawRows.lean) 的 `correct_compact`。
3. [Rational](Rational.lean) 证明所有标签的严格不等式同时开放，并在严格排除的一侧取有理参数和有理系数。
4. [Four](Four.lean) 回到实际恰次、所有分母和所有有限实频的结论。

\(0\le\theta<1\) 为有意义的保留比例范围。形式定理仅需 \(\theta<1\)，负值时没有满足宽度条件的子箱。
