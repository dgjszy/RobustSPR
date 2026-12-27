# 变首项七阶

[公开定理](../../../../RobustSPR/VariableLeading.lean) `SPR.N7.variableLeading` 由首一八阶定理推出。全部接触和频率均指原箱，只有弱分子固定首项为一。

- [Word](Word.lean) 和 [Reverse](Reverse.lean) 在两个方向之一取得 11223344 或 11223345。倒频的高度按 \(-\omega^2 l/r\) 变换，\(r\) 为反转后的正归一化因子。倒读第二笔只可能在区 1 或 2，奇轴符号确定区 1。
- [Charts](Charts.lean)、[Positions](Positions.lean) 把前六个点定位在两套实际三次轴根之间。交替端按原箱极值选取，活动首项在倒向成为活动常数项。
- [Widths](Widths.lean) 保留奇宽的三次项。弱奇第二根处的严格正值提供晚归情形所需的最后一条根序。
- [Forward](Forward.lean) 分别调用 [BalancedRootCharts](../BalancedRootCharts.lean) 与 [ProjectiveCubicWidth](../ProjectiveCubicWidth.lean)。前提包括实际幅度、根序、差值和每个谱的非负性。
- [Exclusion](Exclusion.lean) 结合[一般交替列](../../General/Regular/README.md)完成七阶原始量词。
