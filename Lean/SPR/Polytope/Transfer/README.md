# 任意 n≥4 的严格稳定三顶点反例

`Result.lean` 中 `higher_counterexample` 是无外加证书的完整一般阶根：每个n≥4
有三个首一实际n次实多项式，其整个闭凸包严格Hurwitz，而全部deg B≤n+1的固定
实分子都不能令原商在全凸包、全部有限实频率严格正。

`higher_failure` 和 `higher_three_degrees_failure` 将结果接入统一的顶点数上界与
实际次数定义。`family_affine_independent` 独立证明所构造输入保留三个真实顶点。
当前根输出某个正实ε，不将其类型扩大解释为显式有理ε或整个充分小参数区间。

阅读链：Normalization（同一个非零归一化极限）→QuadraticRemoval（单节点变号与
稠密域消去）→JointRemoval（任意有限节点及次数/常数符号预算）→SeedIndependence
（实际固定种子的低频独立域）→BoundaryObstruction（奇偶分支全部排除）→
StableApproximants（正ε整个凸包严格稳定）→Result（覆盖每个整数n≥4）。

`Perturbation.lean` 从实际正ε族的零频严格性提取常数符号，并将其传到极限，
没有在奇数阶的奇异零频极限分母上作除法。全部分子系数自由，没有预设整除性。
