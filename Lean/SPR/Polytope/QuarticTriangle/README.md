# 四阶三角形的五次分子障碍

`Result.lean` 的 `counterexample` 陈述三个明确首一四次式的整个闭凸包严格
Hurwitz，并排除所有次数至多五的实公共分子；`affine_independent` 证明非退化。
两者分开命名，避免把非退化性只写在注释中。

阅读顺序：

1. `Exclusion.lean`：完整系数空间、原复数商桥接、六频率正权零恒等式。
2. `HurwitzCriterion.lean`：通过排除闭右半平面根证明四阶判据充分性。
3. `ConeSubdivision.lean`：非负三变量锥的四子锥完备覆盖，包括边界。
4. `DeterminantPositive.lean`：实际三角形的行列式静态正性证书。
5. `Result.lean`：全凸包、实际次数和不可行性的最终组装。

行列式的朴素嵌套归一化版本已停止；当前版本逐子区域命名并展开，以避免指数增长的
重复表达式。247个叶子的每个恒等式及符号均由 Lean 检查；Python 仅用于生成初稿，
正式源码、构建和审计不依赖它。没有外部求解器接口或 native_decide。
