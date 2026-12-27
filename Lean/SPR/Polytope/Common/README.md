# 有限顶点族与分类公共层

`Definitions.lean` 定义真实多项式凸组合、闭单纯形、全凸包严格稳定、同一个公共
分子，以及 `Universal n m k`：每个非空、至多m个首一实际n次顶点的严格稳定凸包，
都有同一个实际k次分子，使原商在全部有限实频率严格正。允许重复点和退化。

本目录的已闭合公开根：

- `low_order_classification`：一、二阶、任意m的n−1/n/n+1三个实际次数；
- `at_most_two_same_degree`：任意正阶、m≤2的同阶存在性；
- `cubic_lower_failure`：n=3,m≥3的实际二、三次分子不保证存在；
- `quartic_three_degrees_failure`：n=4,m≥3的实际三、四、五次均不保证。

`ReflectionTransfer.lean` 和 `StableFactor.lean` 证明带完整次数增量的反射转移。
`bounded_degree_transfer` 的低阶有界次数排除是明确前提；它没有证明任意n阶反例。
`BoundaryContact.lean`、`BoundaryDivisibility.lean` 是一般高阶极限所需的局部引理。
