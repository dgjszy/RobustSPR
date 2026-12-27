# 变首项五阶

[公开定理](../../../../RobustSPR/VariableLeading/Quintic.lean) `SPR.N5.Direct.variableLeading` 从[六阶接口](../../N6/Definitions/GeneralBox.lean)获得 \(P_6\)，再用[正则交替列](../../General/Regular/README.md)排除五阶失解。

1. [Order](Order.lean) 把六个区号固定为 112233。后四个点由同一奇上边和两个偶端提供。真高低以轴值区分。
2. [Band](Band.lean) 对两条偶边构造正首项七次多项式。在边根和后四个接触点上都能严格定号。
3. [Exclusion](Exclusion.lean) 用四次介值定理找到八个有序读数，代入拉格朗日首项公式得到矛盾。

全部系数都允许独立冻结。`V 5` 对同一个恰五次分子要求所有有限实频，包括零频。
