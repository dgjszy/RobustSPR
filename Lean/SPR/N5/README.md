# 五阶公共分子的显式构造

另见[任意首项](Raw/README.md)与[两个端点的统一构造](Proper/README.md)。后者对固定常数和固定首项两类箱均保留所有其他可能的退化位置。

[公开定理](../../../RobustSPR/N5.lean)与[原命题](Definitions/Frequency.lean)给出同一个恰五次分子，对独立闭系数箱内每个分母及每个实频率均严格正实。核心构造见 [RootBandNumerator.lean](Synthesis/RootBandNumerator.lean)。

## 从根带到分子

对正宽稳定箱，令 `RootBands` 的八个端点按以下次序排列

$$0<e_L<e_U<B<b<f_L<f_U<c<C.$$

在 $t=\omega^2\ge0$ 写分母的偶、奇部为 $E,O$。奇部的两个系数极值给出
$O_-=(t-B)(t-C)\le O\le O_+=(t-b)(t-c)$。比较一次项得到 $B+C-b-c=\overline a_2-\underline a_2\ge0$。
偶部介于 $\underline a_1(t-e_L)(t-f_U)$ 和 $\overline a_1(t-e_U)(t-f_L)$ 之间。

取 $L=t(t-c)$、$U=(t-B)(t-b)$、$z=C-B$，并令

$$k=\underline a_1\frac{f_U-e_L}{c},\qquad
m=\overline a_1\frac{f_L-e_U}{b-B},\qquad H=O_+-z(t-B).$$

两次应用[嵌套区间二次式不等式](../Common/QuadraticEnvelope.lean)，分别用
$[e_L,f_U]\subset(0,c)$ 和 $[B,b]\subset(e_U,f_L)$，即得 $kL<E<mU$。

选分子的偶、奇部为 $E_N=z(kL+mU)$、$O_N=kmH$。这两个二次式确定六个实系数，五次项系数为 $km>0$。
对每个箱员，原配对恰好等于

$$
E_NE+tO_NO
=z\big[E^2+(E-kL)(mU-E)\big]+km\,t\,R(O),
\qquad R(O)=z(t-c)U+HO.
$$

方括号严格为正。余项对 $O$ 仿射，两个端点满足

$$R(O_+)=O_+^2,\qquad R(O_-)=(t-B)^2 J,\qquad J=O_+-z(t-C).$$

令 $u=t-B$, $p=b-B$, $q=c-B$。由根和关系得 $p+q\le z$，故

$$4J=(2u-z-p-q)^2+(z-p-q)(3z+p+q)+4pq>0.$$

因此整个奇部区间上 $R(O)\ge0$。在 $t=0$ 和余项取零的根端点，严格性仍来自同一个偶部估计。若系数区间退化，先取包含原箱的正宽稳定扩张，再将该扩张的一个分子限制到原箱。所有尺度均在正宽箱上定义。

## Lean 阅读顺序

| 步骤 | 入口 |
|---|---|
| 全箱、全频率和次数的原陈述 | [Frequency](Definitions/Frequency.lean)、[General](Definitions/General.lean) |
| 从 Hurwitz 得交错，再从角点得到统一根带 | [HermiteBiehler](Preliminaries/HermiteBiehler.lean)、[RootBands](Preliminaries/RootBands.lean) |
| 构造分子、配方及全箱正性 | [RootBandNumerator](Synthesis/RootBandNumerator.lean) |
| 退化系数区间 | [StableExpansion](Critical/StableExpansion.lean) |
| 公开定理、依赖与公理审计 | [N5.lean](../../../RobustSPR/N5.lean)、[Audit](../../../Audit.lean) |
| 变首项与低一次分子 | [Raw](Raw/README.md)、[Proper](Proper/README.md)、[FixedFourth](FixedFourth/README.md)、[Block](Block/README.md) |
| 辅助问题的精确支撑及较高一次的最大比例 | [FixedFirst](FixedFirst/README.md)、[Saturation](Saturation/README.md)、[九阶分离应用](../N9/Separated/README.md) |
