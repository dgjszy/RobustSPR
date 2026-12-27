# 两项自由的六阶起点

一次与四次系数各有正宽，其余五项独立退化。[Box](Box.lean) 写出整数端点与四个真实分隔点。[Rows](Rows.lean) 将配对转为六行线性式，[Certificate](Certificate.lean) 用六个平方频率推出矛盾。辅助的七次排除要求所有系数非负。

[All](All.lean) 将零常数排除与低次排除推广到所有六阶以上的位置超集。[Series](Series.lean) 给出归一到常数 1 后的逐系数控制。[Threshold](Threshold.lean) 合并一至五阶结果。

经 [VariableLeading.lean](../../../../RobustSPR/VariableLeading.lean) 接入原题六阶全称解。`forcedConstant`、`forcedDegree`、`coefficientSeries` 和 `degreeThreshold` 各自保留原题可解性。辅助限制不会给出原题反例。
