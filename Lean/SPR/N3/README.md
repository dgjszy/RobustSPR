# 三阶任意首项

[Raw](Raw.lean) 处理正首项也可独立变动的三阶全箱。令升幂系数区间为 \([\ell_i,u_i]\)。真实端点组合的严格 Hurwitz 性给 \(u_0/\ell_1<\ell_2/u_3\)。在中间取 \(q\)，以 \(b=e+qs+s^2+es^3\) 为分子。选同一个小正数 \(e\) 使 \(e u_2<q\ell_1-u_0,\ e u_1<\ell_2-q u_3\)，清分母后平方频率多项式的四项系数全部正。

本模块还用既有低阶结论给出零至三阶的全称结果。参见[主入口](../../../RobustSPR/VariableLeading.lean)中 `SPR.General.Direct.rawSmallOrders`。
