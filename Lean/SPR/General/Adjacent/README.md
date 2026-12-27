# 相邻自由项的双端消元

公开入口为 `SPR.General.Direct.adjacentCriterion` 和 `SPR.General.Direct.adjacentTail`。

1. [Euler.lean](Euler.lean) 给出共同带权导数，并用两个 Wronskian 证明非零频率上的正性。
2. [Cancellation.lean](Cancellation.lean) 从任意满足符号与配对条件的 `Direction` 一次消去两个额外系数。
3. [Criterion.lean](Criterion.lean) 对一只箱给出严格可解及排除非零弱解的两个充要条件，接通首一箱 `BlocksEnds`。
4. [Translation.lean](Translation.lean) 假设某阶相邻两项有反例，推出任意双向补项与偶阶两项反例。位于两端的相邻对已由 [Success](../Success/README.md) 排除。

本目录没有假设也没有证明内部相邻两项真的出现反例。
