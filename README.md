# RobustSPR

[项目状态与复核](STATUS.md) · [v1.1.0 发布说明](https://github.com/dgjszy/RobustSPR/releases/tag/v1.1.0) · [从旧库迁移](docs/Migration.md)

首一区间多项式族的公共严格正实分子存在性，恰好在 **九阶及以下** 普遍成立。允许首项系数也独立变化时，界降为 **八阶及以下**。本库用 Lean 4 证明两条分类定理，并给出超出界限的反例。

对于指定阶数 `n`，每个可变系数独立取遍实闭区间，允许任意区间退化。若全箱分母都具有指定次数且严格 Hurwitz，则要求存在**同一个**恰 `n` 次实分子 `b`，满足 `b₀ bₙ ≠ 0`，并且

$$
\forall a\in K,\quad \forall \omega\in\mathbb R,\qquad
\operatorname{Re}\frac{b(i\omega)}{a(i\omega)}>0 .
$$

频率包括零和负数。超过阶数界意味着存在严格稳定的失败箱，特定箱仍可能有解。

## 使用

在仓库根目录运行，工具链及 mathlib 均锁定为 `v4.37.1`。首次构建可先下载 mathlib 缓存。九阶的 [Mnear](Lean/SPR/N9/Radial/Mnear.lean) 和 [Mfar](Lean/SPR/N9/Radial/Mfar.lean) 用大整数核验系数符号。请在编译时将单个自然数的大小上限设为 512 MiB。下方命令只对本次构建生效，同时将并行度限制为 2。

```sh
lake exe cache get
LEAN_NAT_MAX_SIZE=536870912 LEAN_NUM_THREADS=2 lake build
lake env lean Audit.lean
```

默认构建包含审计。第三条命令可单独重做公理与依赖检查。正式证明不要求 Python、外部求解器或运行时生成证书。

```lean
import RobustSPR

open SPR.General

example (n : ℕ) : (V n ↔ n ≤ 8) ∧ (P n ↔ n ≤ 9) :=
  Direct.orderClassification n

example (K : Box 9) (hs : K.Stable) : ExactNumerator 9 K.Contains :=
  Direct.monicExact (by decide) K hs

#check Direct.variableLeadingExact
#check Direct.realExactIff
#print axioms Direct.orderClassification
```

[Main.lean](Main.lean) 组装两个阶数界。[Common.lean](RobustSPR/Common.lean) 统一分子端点条件。`P` 的定义见 [Boxes.lean](Lean/SPR/General/Boxes.lean)，`V` 的正首项约定见 [Even.lean](Lean/SPR/General/Lift/Even.lean)。对任意实端点，[RealBox](Lean/SPR/General/Signed/Box.lean) 先检查全部独立系数选择，再由全箱稳定性要求每一件都保持指定次数。`Direct.realExactIff` 给出这个版本的完整分类。

## 按主题阅读

可直接 `import RobustSPR.N8` 等分入口。原有的 `import SPR` 和公开定理名继续可用。

| 主题 | 公开入口 | 证明导读或底层实现 |
| --- | --- | --- |
| 定义、Hurwitz、系数转换 | [Common](RobustSPR/Common.lean) | [公共工具](Lean/SPR/Common)、[一般理论](Lean/SPR/General) |
| 一般阶、宽箱、位置与半径 | [General](RobustSPR/General.lean) | [半径界](Lean/SPR/General/RadiusBound)、[固定因子](Lean/SPR/General/FixedFactor) |
| 变首项、任意实端点与支撑数 | [VariableLeading](RobustSPR/VariableLeading.lean)、[Main](Main.lean) | [五阶](RobustSPR/VariableLeading/Quintic.lean)、[九阶反例](RobustSPR/VariableLeading/Nonic.lean)、[跨阶传递](Lean/SPR/General/Lift) |
| 零至四阶 | [N3](RobustSPR/N3.lean)、[N4](RobustSPR/N4.lean) | [低阶](Lean/SPR/N3)、[四阶直接构造](Lean/SPR/N4) |
| 五阶 | [N5](RobustSPR/N5.lean) | [根带与二次包络](Lean/SPR/N5) |
| 六阶 | [N6](RobustSPR/N6.lean) | [比例端点与重心](Lean/SPR/N6) |
| 七阶 | [N7](RobustSPR/N7.lean) | [末端排除](Lean/SPR/N7) |
| 八阶 | [N8](RobustSPR/N8.lean) | [两端与正则接触](Lean/SPR/N8) |
| 九阶 | [N9](RobustSPR/N9.lean) | [最终排除与空表复核](Lean/SPR/N9) |
| 十阶及以上 | [N10Plus](RobustSPR/N10Plus.lean) | [十阶有理反例](Lean/SPR/N10)、[十一阶起的稀疏反例](Lean/SPR/N11) |
| 降低分子次数的限制 | [DegreeNecessity](RobustSPR/DegreeNecessity.lean) | [五、六阶反例](Lean/DegreeNecessity) |
| 稳定线段与多面体 | [Segment](RobustSPR/Segment.lean)、[Polytope](RobustSPR/Polytope.lean) | [线段插值](Lean/SPR/Segment)、[多面体分类](Lean/SPR/Polytope) |

[Audit.lean](Audit.lean) 检查主要定理的陈述与证明依赖，遍历导入的 `SPR` 公开及私有定理，传递公理仅允许 `propext`、`Classical.choice`、`Quot.sound`。合库前的版本、对应关系与维护约定见[迁移说明](docs/Migration.md)。
