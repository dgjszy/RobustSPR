# 稳定线段的实际 n−1 与 n+1 次分子

`Derivative.lean` 用复根对数导数公式覆盖单点与重合端点。
`SegmentProper.lean` 从原线段插值链取严格真有理分子，并以小幅n−1次项取得实际次数。
尾部控制在`ProperPerturbation.lean`通过乘以1+ω²后的正极限证明，不从采样推断。

`ImproperPerturbation.lean` 使用一个固定的n+1次方向，减去各分母对应的纯虚线性项
后证明正实部尾限；`SegmentImproper.lean`对两端点选同一个gain及ε，保持原分母。

`ProperUniversal.lean` 的 `lower_classification` 和 `same_classification` 已给出
这两列对所有n≥1、任意m的完整双向分类。
`ImproperUniversal.lean` 的 `at_most_two_three_degrees` 覆盖每个正阶和m≤2的三列。

三阶三角形四次存在性仍由`CubicSynthesis/`单独处理，不能由这些线段结果推出。
