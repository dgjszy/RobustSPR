# 五阶分母与最高比例的六次分子

[公开定理](../../../../RobustSPR/VariableLeading/Quintic.lean) `SPR.N5.Direct.maximalSextic` 和 `interfaceRatio`。对任意全箱严格 Hurwitz 的正首项五阶箱，允许全部退化，存在恰六次辅助分子 \(g\)，每个有限实频上对全箱严格正实，且
\[
 g_5>0,\qquad g_6/g_5=\ell_5/u_4 .
\]
[任意阶上界](../../General/Interface/README.md)表明这是最大可能比例。反序与凸合后得到接合系数的精确严格可行区间，见数学推导。原题的同次分子由 [Raw](../Raw/README.md) 另行给出。

1. [Base](Base.lean)、[Prices](Prices.lean)、[Reserve](Reserve.lean)、[Window](Window.lean) 选定第二个奇根的共同范围。
2. [Polynomial](Polynomial.lean)、[Edges](Edges.lean)、[High](High.lean) 在三个接触点加三次修正，处理高端最高项相消。
3. [Gap](Gap.lean)、[Half](Half.lean)、[Low](Low.lean) 在最低角支付修正项。
4. [Inside](Inside.lean)、[Expansion](Expansion.lean)、[Endpoint](Endpoint.lean) 证明真实分母上的全频严格性及实际次数。
5. [Ratio](Ratio.lean) 倒读得到正频严格端点，与原题解凸合，应用见[九阶双尺度](../../N9/Separated/README.md)。
