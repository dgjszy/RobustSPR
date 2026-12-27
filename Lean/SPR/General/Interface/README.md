# 两段频率的共享系数

对 \(n\ge1\) 的正首项独立箱，额外一次严格分子 \(g\) 满足 \(g_{n+1}u_{n-1}\le g_n\ell_n\)。[Bound](Bound.lean) 中 `bound` 把原箱记为 `K.flip`，故等价地用 `K` 的低端两个位置书写。此处不要求存在这样的分子。

[Reflect](Reflect.lean) 用 \(s^{n+1}g(1/s)=r+s d(s)\) 将高端系数改写为低端的 \(r,d_0\)。在非零实频上，等价的配对为 \(\Phi_a(d;t)-r O_a(t)\)。由独立性可同时选常数最小、一次项最大的真实分母，在零频取得必要上界。[Blend](Blend.lean) 的 `Endpoint` 允许零频等号，`Fits` 在所有有限频率严格。两者均要求实际次数 \(n\)、正首项和正常数，`Fits` 还把常数归一为 1。可行端点与原题解之间可作凸合。

五阶达到极值的具体构造在 [N5/Saturation](../../N5/Saturation/README.md)。
