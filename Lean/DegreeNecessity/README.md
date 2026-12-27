# 六阶公共分子的次数必要性

完整定理：`SPR.DegreeNecessity.counterexample`；公共入口
`RobustSPR/DegreeNecessity.lean` 中为 `SPR.DegreeNecessity.sextic_counterexample`。
精确合取陈述为 `Result.lean` 中的 `Statement`，没有附加前提。

该例的六个系数均在正宽闭区间内独立变化。全箱严格 Hurwitz；`Basic.witness`
给出同一个实际次数为六的实分子，使所有分母、所有实频率的商实部严格为正。
任意非零、次数不超过五的实多项式均不能使全箱全频率的商实部非负。
这是对普遍降阶要求的六阶反例。

另见 [五阶箱的次数下界](QuinticCounterexample.lean)，其中含六个测试频率的有限见证。

## 文件与证明顺序

1. `Basic.lean`：实际有理区间端点、正宽度、显式六次分子。
2. `RootBands.lean`：六个有理节点上的全箱符号、严格交错根及因式分解。
3. `Stability.lean`：正留数与谐振项实部证明全部复根在左半平面。
4. `Squares.lean`：四个静态平方恒等式及四次余因子的全半轴严格正性。
5. `Witness.lean`：内缩箱的严格化、同一分子的全箱全频率结论。
6. `PolynomialBounds.lean`：任意低次多项式的坐标桥接、最高系数非负、无穷远必要行。
7. `Exclusion.lean`：四个真实角点频率行、正有理权重、完整低次空间排除。
8. `Result.lean`：合并成无条件完整实例。

`Poly6` 与 `Vec7` 采用降幂顺序；论文的系数表采用升幂顺序。
正式证明直接使用 Lean 静态源码，不读取 JSON，也不运行 Python。

## 构建与审计

在工程根目录运行：

```sh
lake build
```

仅构建实例：

```sh
lake build DegreeNecessity.Result
```

默认 `Audit.lean` 对所有导入的 `SPR` 公共及私有定理收集传递公理，包括此目录。
允许公理为 `propext`、`Classical.choice`、`Quot.sound`。
