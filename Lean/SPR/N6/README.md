# 六阶形式化入口与证明边界

这里证明 `RobustSPRStatement`，允许任意区间退化。
公开主定理是 `RobustSPR/N6.lean` 中的 `SPR.N6.Direct.robustSPR`。

## 原命题

六个系数分别取独立实闭区间，允许任意退化。假设箱内每个首一六次多项式严格 Hurwitz，
则存在同一个实系数、恰六次多项式 b，使箱内每个 a、每个实频率 ω 都满足
`Re(b(iω)/a(iω)) > 0`。准确定义位于 `Definitions/Frequency.lean`，其中包含所有退化区间。
五个先前子类定理仍保留；一般 n 阶结论不由本定理推出。

## 上比例端点的现行证明

取 $M=(c-A)/(b-B)$。高频用 $u=1,\ v=t-b$，低频用 $u=t,\ v=B-t$。
从四个接触权重和偶宽度的值、导数形成齐次二次式 $p u^2+q u v+r v^2$。
高频式等于原核心的正倍数，低频再多一个正因子 $B^2$。等式在 $t=0,B,b$ 也成立。

| 证明步骤 | Lean 模块，路径以本目录为起点 |
|---|---|
| 四点权重、差商、原核恒等式 | `Algebra/Tail/UpperRatio/{Quadratics,PoleSource,FrequencyBridge}.lean` |
| 编码指数单射、无进位的整数位检查及实数正交域判号 | `Algebra/Tail/UpperRatio/DigitSign.lean` |
| 两个根隙次序的 16 个全参数判号 | `Algebra/Tail/UpperRatio/{SignTests,Signs,FrequencySign}.lean` |
| 宽度齐次性、零宽度面和零频归一化 | `Algebra/Tail/UpperRatio/{WidthScale,RootScale}.lean` |
| 原箱的高低频判号与同一分子综合 | `Construction/UpperRatioTails.lean`、`Synthesis/UpperRatioTails.lean` |

每个根隙次序有一条频带用三个系数，另一条在一个频率切点用五个系数。四个判号先乘
严格正的 $(2+Ak)^6$。Lean 从同一套算术公式构造这 16 个表达式，利用指数单射与
系数绝对值上界，将一次整数运算的位检查传回全部实参数。正式构建只需要 Lake 和 Lean。
旧版逐项系数证书的来源见[迁移说明](../../../docs/Migration.md)中的六阶仓库快照。

## 下比例端点的高频证明

当 $m=1$，前两条偶宽度给出 $A-a≤ b-B$。四点的一阶矩随后把原零方向写成若干非负项之和，
一次覆盖整个 $t≥ b$，含接触点 $b,c$。主定理直接调用这一端点，比例中项由已有比例凹性处理。

## 下比例端点的低频证明

比例 \(m=1\) 的低频混合二次式现由四点重心估计在整个闭区间 \([0,B]\) 上直接证明。
`Algebra/Tail/LowFirstCentroid.lean` 从原偶宽度推出频率估计，并用原基准平方支付重心亏量。
`Construction/LowFirstCore.lean` 将它接入原综合。该部分由 17 个正式 Lean 文件、2,296 行减为
2 个文件、723 行（含注释和空行）。原三项频率 Bernstein 证书及 5,410 个余量和乘子单项式均已移出正式库。

## 首带、上内带和上基准余项

首带在两个闭插值区间上使用 15 个控制量，直接由六参数多项式的正性判据证明。
上内带的相邻区段共用两行端点控制量；30 个不同控制量中，6 个只需根隙正，
18 个只用第二条宽度条件，6 个用两条宽度条件。上基准余项由实际根组的乘积
比较在全实轴严格为正，倒数根也使用同一引理。

## 通往一般命题的已核验链

| 数学内容 | 主要模块（本目录内） |
|---|---|
| 原命题与频率配对的准确等价 | `Definitions/Frequency.lean` |
| 原独立箱四个实际奇偶角、逐点极值及固定分子四角等价 | `Definitions/Box.lean` |
| 全Hurwitz根相位和严格奇偶交错 | `Preliminaries/HurwitzPhase.lean`, `HermiteBiehler.lean` |
| 实际六偶根与三条原系数宽度 | `Preliminaries/EvenGeometry.lean` |
| 严格奇部包络、同一个实际比例及上界等号分类 | `Preliminaries/OddEnvelope.lean`, `RatioEndpoint.lean` |
| 候选、重心、四个接触及实际商多项式 | `Construction/Candidate.lean`, `Barycenter.lean`, `Contacts.lean`, `Quotients.lean` |
| 根隔离、F(C)>0、所有实际商恰四次 | `Construction/NumeratorRoots.lean`, `LastRoot.lean`, `Quartic.lean` |
| 基准下残余及全轴上残余正性 | `Construction/BaselinePositive.lean`, `UpperResidual.lean` |
| 两个上奇商在[A,c]严格正 | `Construction/UpperInner.lean`, `Algebra/UpperInner/` |
| 下奇首带[a,A]严格正 | `Construction/FirstBand.lean`, `Algebra/FirstBand/` |
| 中央下奇带[B,b]无条件于局部证书的正性 | `Synthesis/FrequencyAssembly.lean` |
| 同一比例的准确二次商，接触点也覆盖 | `Construction/RatioQuotient.lean` |
| 奇部零点严格性及原箱严格提升 | `Synthesis/CandidateLift.lean`, `StrictLift.lean` |
| 两个弱尾部接成四个全半轴弱源 | `Synthesis/WeakTails.lean` |
| 剩余尾部的准确比例证书接口 | `Synthesis/TailRatio.lean` |
| 原系数相对宽度及固定常数项子类 | `Construction/RelativeWidth.lean`, `Synthesis/Baseline.lean`, `Synthesis/RelativeWidth.lean` |
| 剩余原箱区域的准确限制 | `Synthesis/Remaining.lean` |
| 固定奇部和固定a2/a4的原箱综合 | `Synthesis/FixedOdd.lean`, `FixedSecondFourth.lean` |

六阶独立于五阶综合定理。公共 Hurwitz 定义见 [Hurwitz.lean](../Common/Hurwitz.lean)。
