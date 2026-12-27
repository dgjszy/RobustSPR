# 八阶独立区间族的 Lean 证明

**公开定理 `SPR.N8.robustSPR : SPR.General.P 8` 已证明。** 命题定义在
[Boxes.lean](../General/Boxes.lean)，声明与最终组装在 [N8.lean](../../../RobustSPR/N8.lean)，
经 [SPR.lean](../../../SPR.lean) 导出。
本目录的每个文件均进入 Lake 默认构建和 [Audit.lean](../../../Audit.lean)。
证明不读取研究脚本、运行日志或外部证书。

## 量词与公开结论

普通箱的八个非首项系数各自独立地取遍实闭区间，允许区间退化。全箱每个首一
八次分母严格 Hurwitz。严格解为同一件恰八次实分子，覆盖所有成员及所有实频率，
含零和负频。下表中弱解为非零、至多八次、同样覆盖全箱全频率而实部非负的实分子。
`K.HasSPR` 表示上述严格解存在。函数 `ratioRe a b w` 的第一个参数为分母。

全局 41 项含无穷端 2 项、首负 22 项与首正重复 17 项。前 36 项的排除汇总在公开入口的 `fiveFailureCases`。
最后五项分别在下表所列入口消去。下列定理统一以 `SPR.N8.` 为前缀。

|必要条件|本步排除的物理词与切点|排除引理|余项数|
|---|---|---|---:|
|`fourFailureCases`|首负 112344567，(3,7)|[Comparison.noReverse](Comparison/Close.lean)|4|
|`threeFailureCases`|首正 011234566，(4,6)|[Upper566.noDirect](Upper566/Close.lean)|3|
|`twoFailureCases`|首正 011234456，(4,8)|[Lower445.noRun](Lower445/Close.lean)|2|
|`oneFailureCase`|首正 012334566，(2,6)|[Data33.no012](Enter12/Close.lean)|1|
|`robustSPR`|首正 011334566，(3,6)|[Data33.no011](Raw11/Close.lean)|0|

下列中间结论保留各自的适用条件。

|定理|输入和结论|
|---|---|
|`fiveSystemIff`|原题失败等价于下述五个切点对之一存在实际 `FiniteSystem`。|
|`crossingFailureCases`|从失败推出带真实双极点数据的负读见证或四个正读之一的真实边界序列。|
|`sharedFailureCases`|排除正读 011234466 后的五项必要条件。|
|`fixedParity`|固定所有偶次系数或所有奇次系数，原箱有严格解。|
|`weakZero`|弱解常数为零，原箱有严格解。|
|`properSubbox`|有弱解时任意真子箱有严格解，允许只内移一项的一端。|
|`fixedConstantProper`|所有分母常数相同，且有次数小于八的弱解，原箱有严格解。|
|`twoWeakDirections`|两个弱解互不为正倍数，原箱有严格解。|
|`strictVertex`|弱解在某实际角的全部正频点严格。若次数小于八，或能排除指定另一角的四个平方因子，则原箱有严格解。|
|`weakFailureIff`|有给定弱解时，原箱失败等价于该弱解在原箱的某个 `DirectTest` 成立。|
|`octicFailureCases`|从任一原题失败选取正宽失败见证或正宽起始箱上的真实平移序列，保留极限的九个紧化节点。|
|`octicFailureIff`|原题失败等价于存在一个属于全局清单的 `FiniteSystem`。|

## 两个容易混淆的有限判据

1. [SameBox](Obstruction/SameBox.lean) 的 `DirectTest` 固定弱分子与原箱。
   表由 [Origin.Exclusion](Origin/Exclusion.lean) 给出，首正 22，首负 22，
   无穷端 2。零端及双端已经排除。`hasSPR_of_two_strict_corners` 还证明任意
   两个不同角都在全部正频上严格即可。这里的角是 [BoxCorners](BoxCorners.lean)
   定义的实际顶点 `parityCorner K e o`，两个布尔量分别选择偶轴和奇轴的端点。
2. [System](Obstruction/System.lean) 的 `FiniteSystem K b k p q` 用于原命题的
   **存在性反证**。允许改变见证箱与弱分子。首正词来自重复序列的一层，只余 17。
   首负 22、无穷端 2。见 [精确切点清单](RemainingLists.lean) 和
   详见 `RobustSPR.N8` 中的各步归约。
   不能仅据重复词限制，在一个指定的首正失败箱上删除其余首正词。
   `fiveSystemIff` 在这个全局存在性问题中进一步把首负限制为 (3,7)，
   首正限制为 (2,6)、(3,6)、(4,6)、(4,8)。逆向使用 `FiniteSystem.failed`。

`FiniteSystem` 的各项直接用实代数数据表示。先外扩再首失，故可以选全正宽见证。
[Widths](Obstruction/Widths.lean) 证明平移和保留正比例的上偶宽仍保持各宽正。
[Bands](Obstruction/Bands.lean) 的十四个读数恢复全箱稳定，允许同带的两根重合。
[Ray](Obstruction/Ray.lean) 以半轴最小值为步骤，约去零点或正根的平方，
至多八层恢复整个非负半轴的非负性。[Rows](Obstruction/Rows.lean) 仅用
正的平方频率、真实角和交替高度。若有严格解，七次交叉式在九点严格交替，
或在八点严格交替且第七系数为正，两种情形均矛盾。
[Factors](Obstruction/Factors.lean) 同时提取四件角谱内的一切指定平方因子，
四个余式仍在全半轴非负，正则图总次数至多 14，无穷端图至多 12。

## 阅读路线

- [FirstLoss](FirstLoss.lean)、[FixedAxis](FixedAxis.lean)、[Widths](Widths.lean) 从原题
  接一般首失，固定轴时直接严格化。两轴活动时 [WeakReference](WeakReference.lean)
  给出七或八次弱参考。它至多含一个原点因子，其余部分严格 Hurwitz。
- [ContactDeterminant](ContactDeterminant.lean)、[ScalarContactMoments](ScalarContactMoments.lean)、
  [CanonicalContact](CanonicalContact.lean)、[FiniteContact](FiniteContact.lean)
  从全部九列得到恰九行，端点重选后恢复实际分母和高度。[Rigidity](Rigidity/Rows.lean)
  证明九行上非负的测试分子成比例。
- [PhaseChart](PhaseChart.lean) 的图、前后两个切点决定弱区号。
  [ContactWord](ContactWord.lean)、[BandPaths](BandPaths.lean)、
  [Survivors](Survivors.lean) 用真实相位、分离根带和严格变号链筛选。
  `Orientation/` 实现正读与真倒读。`Early/`、`ThreePairs/`、`Middle/`、
  `Head/`、`Third/`、`Reflection/`、`Origin/` 分别接不同的物理排除。
  七阶目录只借用各自假设已在八阶验证的代数引理。
- `Translation/` 和 `Boundary/` 在正首高度下平移平方频率，重新取首失。
  [FullBounds](FullBounds.lean) 在取极限前控制全部次数用满时的首隙。
  `Recovery/` 恢复极限九个严格有序的紧化位置，容纳首点到零及末点逃到无穷。
  [Common](Recovery/Common.lean) 证明给定起始箱的保留比例和单位弱极限唯一。
  [Packet](Packet/Factors.lean) 给出 011334566、012334566 的真实极限谱因式。
- `Inversion/` 只在分母常数固定时把倒置家族作为新的独立首一箱。
  [Infinity](Infinity/Sheets.lean) 对可变常数保留逐个分母的首幅，给两个无穷端词
  共同的七次谱。[低谱](Infinity/Factors.lean) 提取一次、三次余式，
  [实际高度](Infinity/Heights.lean)与[弱轴符号](Infinity/AxisSigns.lean)给出六个弱根区间。
  [末根次序](Infinity/LastPair.lean)、[无穷端排除](Infinity/Exclusion.lean)
  已对两词整体闭合。
- [N8.lean](../../../RobustSPR/N8.lean) 的 `regularFailureCases` 至 `sharedFailureCases`
  逐层使用各目录的 `Catalogue.lean`。其中 [QuarticCost](QuarticCost/Catalogue.lean)
  处理倒读 113344567。[Shared44](Shared44/Catalogue.lean) 将同一斜率送入
  [Price44](Price44/Close.lean) 的闭区间树，排除正读 011234466。
- [Reverse567](Reverse567/Catalogue.lean) 把最后一个负读词 112344567 倒读为
  012334566。[读数](Reverse567/Read.lean)和[映射](Reverse567/Physical.lean)
  使用同一箱与弱分子。由[早段增益](Reverse567/Gain.lean)选基准，得到
  [末三笔平方根界](Reverse567/Tail.lean)、[四个交点输入](Reverse567/Crossing.lean)
  与[奇端下界](Reverse567/OddFloor.lean)。[交点转移](Intersection/Physical.lean)
  由两笔真实质量推出 (241)。[Envelope.necessary](Envelope/Apply.lean)
  保留同一末端距离，七片比较在 [Comparison](Comparison/Close.lean) 汇合。
- [Upper566](Upper566/Apply.lean) 使用正读的第一件见证。
  [Lower445](Lower445/Transfer.lean) 选取同一平移序列中的一层。
  两支用 [Dyadic](Dyadic/Arithmetic.lean) 的定向取整，在实数约束下证明每次收紧保真。
  静态子树位于 [Atlas566](Atlas566/All.lean) 与 [Atlas445](Atlas445/Route.lean)。
  内核验证路径、每次收紧及闭子箱覆盖，零宽和分界等号都在覆盖范围内。
- [Source33.necessary](Source33/Necessary.lean) 从两个重复词恢复同一极限上的数据。
  [Units33](Units33/AtW.lean) 控制两词的早段增益。[Enter12](Enter12/Close.lean)
  同时处理首点为零及正的情形。对另一词，[Raw11](Raw11/Tilt.lean) 把倒序支送至
  [Tilt11](Tilt11/Frame.lean)。[Turn11](Turn11/Test.lean) 只改变比较直线，
  [ShiftShort11](ShiftShort11/Exclude.lean) 与 [ShiftLong11](ShiftLong11/Exclude.lean)
  在总长 4/5 两侧排除余下可能。等号由长段处理。
