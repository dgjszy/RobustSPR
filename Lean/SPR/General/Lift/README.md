# 变首项与高一阶首一箱

[公开定理](../../../../RobustSPR/General.lean) · [审计](../../../../Audit.lean)

这里的 \(V_n\) 对全部含正首项的原始独立箱量化，\(P_n\) 是工程的首一命题。允许每一项独立退化。
[原始箱](../WideBoxes/Definitions.lean)按升幂 \(0,\ldots,n\) 编号。负首项情形先同时变号。

## 单箱检验

- [Reversal](Reversal.lean) 定义 Solved，证明分子与分母同时倒序保持综合。零频单独用首项正性。
- [Direction](Direction.lean) 中 Positive 要求次数恰多一、正首常、正实点上为正。
- [Test](Test.lean) 中 Compatible 是两个方向的全频测试、在 \(r>0\) 的一个等式及在 \(-r\) 的一个严格不等式。[Margins](Margins.lean) 和 [Perturbations](Perturbations.lean) 证明原解可构造严格相容的两个方向。
- [Cancellation](Cancellation.lean) 和 [Even](Even.lean) 用对称式的正根消去多余次数，回到同一个恰 \(n\) 次分子。偶数阶无须实点相容条件，两个方向可各自求解。

## 跨阶数

[Extension](Extension.lean) 只添一个充分小的固定正首项。[HighWeak](HighWeak.lean) 在系数单纯形上取得极限弱方向。
[Interior](Interior.lean) 先扣除一次多项式部，再用开右半平面严格正性。
[Exterior](Exterior.lean) 与 [Direction](Direction.lean) 用共同平移给出两侧严格方向。
[Correction](Correction.lean) 处理提前得到原次数以内方向的情形。
[Even](Even.lean) 收口为 \(P_{2m+1}\Rightarrow V_{2m}\)。

保留位置时改用 [SparseInterior](SparseInterior.lean)。只在原活动坐标上扩宽。若原箱未解，必有一奇一偶两项可独立变化。由这两个方向的值及导数排除非零虚频接触，再用 [Margins](Margins.lean) 修正两端。
[Positions](Positions.lean) 得到偶数阶若在 \(S\) 上有反例，则高一阶的首一反例可取支撑 \(S\) 或 \(n-S\)，数目不变。倒读的中心是原次数 \(n\)。

[Counts](Counts.lean) 给固定阶数的计数阈值、反序对称以及要求首项正宽时至多多用一个位置。若 \(P_n\) 已知，任何原始失败位置集都须同时含 \(0,n\)。
本目录没有无条件断言所有奇数阶的两个方向都能直接合成，也没有断言各阶最少自由数已经确定。

## 固定一个读向延拓至所有更高阶

- [Block](Block.lean) 以非负系数归一化单纯形证明任意固定次数的严格排除在小量添项后保留。
- [Sequence](Sequence.lean) 由最高项符号将排除范围再多推一次。由此可依次选择无限多个固定正首项，每项服从任意给定正上界。每个有限前缀均保持原有系数、全箱稳定及失解。
- [Persistence](Persistence.lean) 从任一偶阶失解支撑出发，先选原序或以原次数为中心的倒序，再保持这些绝对位置向高阶首一箱延拓。对应 `evenTail`、`fixedSequence`。
- [Eventual](Eventual.lean) 和 [Exception](Exception.lean) 给计数的最终阈值和阈值以下的奇阶双向不相容判据。见 `eventualCount`、`eventualThreshold` 和 `oddException`。
