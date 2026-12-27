# 正频率反例证书

[公共声明](../../../../RobustSPR/General.lean) · [全库审计](../../../../Audit.lean)

每个频率行在升幂 \(j\) 上的值为 \(\Re((iw)^j\overline{a(iw)})\)。只使用四个实际角
[RawBox.corner](../WideBoxes/Corners.lean)。顶次系数与其余各项同样参与。
下表中的 \(n+1\) 是测试行数上界，与活动系数个数无关。

| 量词 | 公开入口 | 频率、权重 | 列和 |
|---|---|---|---|
| 一只指定稳定箱是否无解 | `SPR.General.Direct.finiteFailure` | 至多 \(n+1\) 个有限正实频，非负实权且至少一正 | 每列非正 |
| 一组指定位置能否产生无解箱 | `SPR.General.Direct.rationalWitness` | 可另选相同支撑的有理箱，至多 \(n+1\) 个正有理频率，正有理权 | 每列严格负 |

两条都保留原始分子实际次数、全箱和全体有限实频。两条都需要全箱严格 Hurwitz。对已给的有理数据，列不等式可由有理运算独立核验。

## 依赖与阅读顺序

- [Separation](Separation.lean) 从每个非零向量有严格负行，得到列和严格负的稀疏非负组合。
- [OpenAxis](OpenAxis.lean) 扩大且仅扩大已有真宽区间，排除一切非零弱方向，并选取正有理频率和四角。
- [Rows](Rows.lean) 和 [Rational](Rational.lean) 先得有限实权，再保持严格负列同时有理化全部端点和权重。冻结项只用一个有理数，仍然零宽。
- [Pin](Pin.lean) 对零组合保留总质量，删去多余一行。这个论证也能处理所有列和恰为零。
- [FixedHull](FixedHull.lean) 在原箱的四条紧曲线上分离。[Finite](Finite.lean) 删除端点行，吸收正缩放因子，并用分子系数非负性证明逆向。

## 原箱的临界状态

`SPR.General.Direct.robustFailure` 给每只稳定输入的额外等价式。含有真闭失解子箱、原箱没有非零弱分子、原端点上有至多 \(n+1\) 个正有理频率和正有理权重使每列严格负，三者等价。原箱端点可以是无理数。

- [OneAxis](OneAxis.lean) 在一个坐标有余量的地方对接触求导。[Opening](Opening.lean) 先得两端同时放宽版。
- [Robust](Robust.lean) 证明弱分子的系数非负，及保持原端点时严格负列等价于排除全部弱方向。
- [Faces](Faces.lean) 在只改变一个端点后把仍存在的全部正频接触限制在同一张面，整个奇偶类固定。[Proper](Proper.lean) 用该面的严格解消去全部接触，包括紧化两端。
- [Frontier](Frontier.lean) 对连续严格嵌套族证明唯一临界值。[Critical](Critical.lean) 保持下端不变，只从下端向原上端增加区间，证明每一失解支撑也有所有真子箱都成功的临界例子。公开入口分别为 `transition` 和 `minimalFailure`。
