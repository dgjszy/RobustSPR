# 任意稳定三阶三角形的实际四次公共分子

最终定理 `synthesis` 对任意三个首一三次实多项式的整个严格 Hurwitz 凸包，
给出同一个实际四次实多项式，使原商在全部有限实频率上实部严格为正。
`SPR.Polytope.cubic_triangle_quartic` 是包含所有至多三点退化族的 `Universal 3 3 4`。

证明阅读顺序：

1. `Pairing.lean`：完整五维系数空间、配对公式、紧化及原商桥接。
2. `Hurwitz.lean`、`Contacts.lean`：从根稳定定义推出三阶 Routh 不等式；
   非零非负三次配对至多一个不同正接触。
3. `CompactPerturbation.lean`、`ZeroPairing.lean`：紧弱解扰动；恒零配对核
   是 `c*s*a_j`，稳定边排除负实比例，原顶点多项式给统一严格化方向。
4. `FiniteSeparation.lean`、`ContactCertificate.lean`：在完整五维空间有限
   分离。保留全部原顶点标签，将零频、每顶点至多一个正接触和无穷远接触
   提取为五个精确矩等式；重复行不要求独立。
5. `Moments.lean`、`Aggregation.lean`：Lagrange 测试多项式证明矩核性质，
   同频合并使用实际凸组合的严格稳定性。无无穷远质量至少四个有限节点；
   一般至少三个。空支集明确排除，不依赖数值矩阵求逆。
6. `ContactFactors.lean`、`ContactCases.lean`：无无穷远、有无穷远且常数项
   正/零三个分支穷尽。零常数分支中两个不同正接触已使共同仿射因子为零，
   简化了书面证明的相应分支。最终 `weak_strictification` 无待补临界假设。
7. `Homotopy.lean`：条件型开闭延拓工具，先选同一个五维归一化子序列，再
   对全部顶点及紧化频率传递极限。该模块自身保留严格化与初值假设。
8. `Result.lean`：构造始终包含于原三角形的收缩路径，证明初值，使用已经
   完成的严格化消去延拓假设，得到 `compact_existence`。小四次项扰动保证
   真实次数四，再由分母配对线性性和 Hurwitz 性得到全凸包原商结论。

存在证明构造了连无穷端点也严格正的解，这是加强的输出性质；原问题本身
不要求无穷远实部极限严格为正。没有排除首项负号、首项消失或低次弱极限，
也没有改变分母或要求分子严格 Hurwitz。允许三个顶点重复和仿射退化。
