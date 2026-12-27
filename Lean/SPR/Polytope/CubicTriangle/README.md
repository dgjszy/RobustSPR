# 三阶三角形的完整三次分子障碍

`Result.lean` 的 `counterexample` 使用三个明确整数系数首一三次式，证明整个闭
三角形严格Hurwitz，同时排除全部实际次数≤3的任意实公共分子；非退化由
`Exclusion.lean` 的 `affine_independent` 单独证明。

根稳定性由显式复根排除证明；四频率正权证书覆盖整个四维分子系数空间。
`cubic_failure` 将反例接入有限族定义，适用于全部m≥3和所需次数k≤3。

对同一类输入，允许恰四次分子时可以保证存在公共解。
[四次综合定理](../CubicSynthesis/Result.lean) `SPR.Polytope.cubic_triangle_quartic`
证明 `Universal 3 3 4`，涵盖退化三角形。结合本目录的反例，四次是对所有这类输入
均能保证的最小分子次数。完整分类见[多面体导读](../README.md)。
