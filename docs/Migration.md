# 合库与版本来源

RobustSPR 的首个提交取自完成九阶验收后的本地正式源码。下表固定各旧库增加迁移链接之前的版本，供复查不同证明或旧引用。旧提交没有并入本库的 Git 历史。

| 旧库快照 | 主题 | 现行入口 |
| --- | --- | --- |
| [nth-order-spr-proof @ d061a39c](https://github.com/dgjszy/nth-order-spr-proof/tree/d061a39cfc00389171510bcc74734ca574005a8a) | 阶数分类、变首项、任意阶理论与线段 | [Main.lean](../Main.lean) |
| [quartic-spr-proof @ 095e0390](https://github.com/dgjszy/quartic-spr-proof/tree/095e0390e7ad02163c1facdf0e9ed6242042ff3a) | 四阶 | [RobustSPR/N4.lean](../RobustSPR/N4.lean) |
| [quintic-spr-proof @ 1c12d18b](https://github.com/dgjszy/quintic-spr-proof/tree/1c12d18bbeb0f16a6e5c27356993a7e2ecb98fd7) | 五阶 | [RobustSPR/N5.lean](../RobustSPR/N5.lean) |
| [sextic-spr-proof @ 4bc3b561](https://github.com/dgjszy/sextic-spr-proof/tree/4bc3b561bc5498558971c1c5f806f31c427291a4) | 六阶 | [RobustSPR/N6.lean](../RobustSPR/N6.lean) |
| [sextic-spr-degree-necessity @ cc8b9c16](https://github.com/dgjszy/sextic-spr-degree-necessity/tree/cc8b9c164e9976e112d6ec8500088f592c0288cd) | 六阶的分子次数下界 | [RobustSPR/DegreeNecessity.lean](../RobustSPR/DegreeNecessity.lean) |
| [septic-spr-proof @ 5742db6a](https://github.com/dgjszy/septic-spr-proof/tree/5742db6ac0c3d0c899837262f8df48690be9bd66) | 七阶 | [RobustSPR/N7.lean](../RobustSPR/N7.lean) |
| [polytope-spr-proof @ 643d90f3](https://github.com/dgjszy/polytope-spr-proof/tree/643d90f3f3e7f72e62b596dd1a0394b8dafd71f2) | 多面体 | [RobustSPR/Polytope.lean](../RobustSPR/Polytope.lean) |
| [spr-counterexamples @ 059e440a](https://github.com/dgjszy/spr-counterexamples/tree/059e440a9ff24f46d45fc733729e777686f62f33) | 十阶及以上反例和任意阶宽箱定理 | [RobustSPR/N10Plus.lean](../RobustSPR/N10Plus.lean)、[General](../RobustSPR/General.lean) |

## 取舍

- 同一问题采用现行证明。五阶采用根带构造，六阶采用比例端点与重心证明。两套已退役的证书分支保留在旧库快照中，审计继续检查它们没有回到主定理的依赖链。
- [八阶](../RobustSPR/N8.lean)、[九阶](../RobustSPR/N9.lean)及[变首项](../RobustSPR/VariableLeading.lean)取自合库时的完整工作区。旧仓库快照不能代表这些定理的最终状态。
- 保留原 `SPR.*` 定理名和 `import SPR`。原总入口的 236 条定理按主题分开，阶数分类保留在 [Main.lean](../Main.lean)。
- [系数转换](../Lean/SPR/Common/Transport.lean)让五、六阶共同使用一个从降幂表示到升幂区间的证明。[端点条件](../RobustSPR/Common.lean)统一首一、正首项和一般实端点的分子要求。
- 五阶箱不存在公共四次分子的[有限反例](../Lean/DegreeNecessity/QuinticCounterexample.lean)也经公共入口导出，并纳入传递公理审计。
- 此库只收录正式证明、构建配置、审计和证明导读。实验、未定稿笔记、论文、机器路径及编译缓存均不作为构建依赖。

## 维护

在仓库根目录使用 Lake。根包 `RobustSPR` 的 [本地证明包](../Lean/lakefile.toml) 沿用原有的内部包名 `nth_order_spr`，以保持已有模块的标识。两者共用一个工具链、依赖锁与编译输出目录，全部源码均在本库。新定理按主题接入 `RobustSPR/` 和 `Main.lean`，并在 `Audit.lean` 中核对公开陈述和公理。

## 从 Lean 4.30.0 升级到 4.37.1

先按 [README](../README.md) 中的命令构建，首次编译两份九阶整数证书时需要设置 `LEAN_NAT_MAX_SIZE`。旧代码可继续使用 `import SPR`。

若在外部证明里重新组装九阶余子式判据，新版 Lean 可能在类型推断期间展开行列式并触及递归上限。可在相关定理前局部限制展开。下面的例子只对这一条证明生效。

```lean
import SPR

open SPR.N9.StaticEnd

attribute [local irreducible] Grid.table Grid.signedMinor Matrix.det in
example {L : Grid} (h : L.M.box.HasSPR) : L.oriented :=
  Grid.oriented_of_synthesis h
```

库内的[余子式证明](../Lean/SPR/N9/Cofactors/Physical.lean)也采用这一方式。直接引用 `SPR.General.Direct.orderClassification` 无需这项设置。
