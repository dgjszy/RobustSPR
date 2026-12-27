# 十阶普通系数箱反例

公开入口在 `RobustSPR/N10Plus.lean`。 `SPR.N10.Direct.counterexample`
给出 B17a 的固定箱和十二组测试。`SPR.General.Direct.counterexample`
给出每个 `n ≥ 10` 的全宽有理箱，每个非零、次数至多 `n` 的实分子
都在某个箱员和某个正频率处给出严格负实部。原命题 `P` 在
[Boxes.lean](../General/Boxes.lean) 定义，允许退化区间，要求一个实际恰
`n` 次的共同严格分子覆盖全部箱员和全部有限实频率。

## 十阶核验顺序

- [Data.lean](Data.lean) 从 B15 的递推和 B17a 的 `q = 1 - 10⁻³⁰⁰`
  定义有理端点，验证十个正宽、四个模型门、四个实际顶点和十二个互异正平方频率。
  前十一组用 B16 的节点，第十二组使用新箱第三组的顶点。
- [Stability.lean](Stability.lean) 验证全箱轴符号，用四个奇根区间和五个偶根间隙
  得到严格交错。[Interlacing.lean](../General/Interlacing.lean) 以正留数给出严格
  Hurwitz 结论。
- [Certificate.lean](Certificate.lean) 用十二组实际数据重算有理矩阵。
  有理逐格误差和小矩阵的精确左逆给出满列秩及严格正的有理零关系。
- [Counterexample.lean](Counterexample.lean) 把矩阵行接到全部十一个分子系数
  和原复比值。实际频率是有理平方节点的正平方根。

## 推广到更高阶

[LowerMoment.lean](LowerMoment.lean) 用同一十二行验证 G13 的低端附加矩严格负。
[LowEndPropagation.lean](../General/LowEndPropagation.lean) 每步在低端增加常数项，
加入一个近零正频率，并用复 Vandermonde 修正保持全部零矩。它先排除更高阶
的实际恰原次严格分子。

[WeakStrictification.lean](../General/WeakStrictification.lean) 实现 B18 的
全宽有理提高。若外箱存在非零共同弱分子，先统一选取小的正 `δ`，使每个内箱分母的
`a(s−δ)` 仍在外箱中。右半平面的严格正实性使平移后的分子对原内箱
全频严格，再用统一的最高项扰动固定实际次数。由此得到外箱对全部非零弱分子的排除。
