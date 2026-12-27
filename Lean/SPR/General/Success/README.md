# 任意首项的成功箱与必解位置

公开陈述在 [General.lean](../../../../RobustSPR/General.lean)。所有系数按升幂编号，允许任意退化，正首项也参加位置计数。只要求同一恰 \(n\) 次实分子在全箱、每个有限实频的严格正实性。

- [EverySupport](EverySupport.lean) 对任意位置集给出一只成功箱和显式分子 \((1+s)^n\)。以分子各系数为下端，每个活动位置独立增加 \(1/(2(n+1))\)。
- [RawRows](RawRows.lean) 与 [Axis](Axis.lean) 用紧化保证对所有成员只需一次修正。一个至多 \(n\) 次的方向若在非零频率严格、首常两坐标非负，就能补成原题要求的恰次解。
- [Parity](Parity.lean) 用任一固定的奇偶块作为弱方向，同一件真实分母修复其全部接触。[Bounds](Bounds.lean) 给失败必须涉及一奇一偶两个位置。
- [Adjacent](Adjacent.lean) 对最低相邻两项用 \(P=tO'_a,\ Q=-E'_a\) 组装分子。两个轴导数消去这两项，配对为严格正的 \(t(E_a O'_a-O_a E'_a)\)。再修正紧化两端。倒读立即得到最高相邻对。

任一位置集都能成功。若某些位置也能失败，[临界箱定理](../Witness/README.md)还给出一只所有真子箱均成功的失解箱。

[LeadingTerm](LeadingTerm.lean) 对全箱和全部有限实频已严格的低次分子，只需统一加入任意充分小的正 \(n\) 次项，其余系数保持原值。见五阶的[应用](../../N5/Proper/README.md)。
