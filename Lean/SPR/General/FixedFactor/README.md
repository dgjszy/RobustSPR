# 固定稳定因子

对全箱严格稳定、原题失解、有非零弱分子的正向区间族，精确判定预给稳定因子乘上所有分母后能否综合。首项可变，乘积保留原有相关性，公共分子实际次数为新分母次数。

1. [Product](Product.lean) 与 [Scale](Scale.lean) 处理乘积后的行列式满射、接触行和两个端点。
2. [Test](Test.lean) 将物理严格全频测试等价于原接触上的低次多项式符号条件。
3. [Moments](Moments.lean)、[Alternation](Alternation.lean) 证明阶数增加 \(q\) 仍失败当且仅当有 \(n+q+1\) 个升序交替接触。[Capacity](Capacity.lean) 给 \(2n\) 个坐标的上界。
4. [Open](Open.lean) 与 [Uniform](Uniform.lean) 为任意指定紧因子集给出同支撑有理严格失解实例，保留两份子箱分子。

公开入口见 [General.lean](../../../../RobustSPR/General.lean) 中 `fixedFactorCriterion`、`singleFactorRepair`、`uniformFactorRepair`。
