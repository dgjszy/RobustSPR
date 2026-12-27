# RobustSPR 项目状态

**v1.0.0 · 2026-12-27**　[版本快照](https://github.com/dgjszy/RobustSPR/tree/v1.0.0) · [使用与目录](README.md) · [合库来源](docs/Migration.md)

## 已在 Lean 中证明的阶数分类

[主定理](Main.lean) `SPR.General.Direct.orderClassification` 对每个自然数阶数给出充要条件。这里的保证针对该阶数的**所有**严格 Hurwitz 独立区间箱。每个闭区间都允许退化。对给定的箱，只选一次恰为指定次数的实分子，要求首常系数均非零，且对全部成员和全部有限实频率严格正实。

| 分母约定 | 普遍保证存在 | 超出范围的结论 |
| --- | --- | --- |
| 首一 `P n` | 到九阶，见 `monicExact` | [十阶及以上](RobustSPR/N10Plus.lean)每阶都有全正宽有理反例。每个次数至多为该阶的非零分子都在某个成员的正频率处给出严格负实部。 |
| 正首项独立可变 `V n` | 到八阶，见 `variableLeadingExact` | [九阶反例](RobustSPR/VariableLeading/Nonic.lean)和[九阶起的全称否定](RobustSPR/VariableLeading.lean)给出精确上界。 |
| 任意实端点 `RealBox n` | 到八阶，见 `realExactIff` | 同一上界适用。[稳定性定义](Lean/SPR/General/Signed/Box.lean)要求每种系数选择均保持指定次数，允许整箱首项为负。 |

其他已形式化的结论包括[任意正阶稳定线段](RobustSPR/Segment.lean)、[有限顶点稳定多面体的三种分子次数分类](RobustSPR/Polytope.lean)及[五、六阶分子次数下界](RobustSPR/DegreeNecessity.lean)。

## 结论边界

阶数界回答何时对每个稳定箱都能保证存在公共分子。超过界限的单个箱仍可能有解。另一问题是构造失败箱至少需要几个非退化区间。[固定数据下的位置定理](Lean/SPR/General/Split/README.md)给出了精确结果。放开测试数据后，本版没有证明[九阶变首项的六个位置](Lean/SPR/N9/Separated/README.md)或[十阶首一的五个位置](Lean/SPR/N10/Sparse/README.md)在一般情形下最少。

## 版本核验

本版沿用 [`7053232`](https://github.com/dgjszy/RobustSPR/commit/70532327afaf6873d49b0806737c16580094ca86) 的全部 Lean 源码、构建配置和依赖锁。里程碑提交只同步文档。Lean 与 mathlib 均为 `v4.30.0`，精确修订见 [lake-manifest.json](lake-manifest.json)。

- 共 7,279 个 Lean 文件。使用本地增量缓存，默认构建通过 15,755 项任务。
- 单独执行 [Audit.lean](Audit.lean) 检查 106,138 条公开及私有定理。传递公理仅有 `propext`、`Classical.choice`、`Quot.sound`。
- 复核时可在具备私库读取权限的环境中运行以下命令。

```sh
git clone --branch v1.0.0 --single-branch https://github.com/dgjszy/RobustSPR.git RobustSPR-v1.0.0
cd RobustSPR-v1.0.0
lake exe cache get
LEAN_NUM_THREADS=2 lake build
lake env lean Audit.lean
```
