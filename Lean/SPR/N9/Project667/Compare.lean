import SPR.N9.Project667.Back

/-!
# The projected strict comparisons retaining both exterior roots
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

theorem paired_logs :
    gap M.a M.L + gap M.a M.o < gap M.a M.N + gap M.a M.W :=
  ((Tag.up M.aL).mul (Tag.up M.ao)).compare ((Tag.up M.aN).mul (Tag.up M.aW))
    (mul_pos (sub_pos.mpr M.aL) (sub_pos.mpr M.ao)) M.paired

theorem back_y :
    M.tailPrice (M.pr M.m) (M.pr M.N) (M.pr M.W) <
    M.tailPrice (M.pr M.y) (M.pr M.N) (M.pr M.W) := by
  have ht := M.transport M.wy.le (M.ym.trans M.ml) M.aN M.jy.ne M.yN.ne'
    (M.yN.trans M.NW) (M.yN.trans M.Nδ).ne'
  linarith only [M.rw₂,M.rw₃,M.front_rises M.wy.le M.ym,M.middle_transport,ht]

theorem back_w :
    M.tailPrice (M.pr M.m) (M.pr M.N) (M.pr M.W) <
    M.tailPrice (M.pr M.w) (M.pr M.L) (M.pr M.o) := by
  have ht := M.transport le_rfl (M.wm.trans M.ml) M.aL M.wj.ne' M.Lw.ne
    (M.wq.trans (M.qn.trans (M.nW.trans M.Wo))) (M.wy.trans (M.yN.trans M.Nδ)).ne'
  linarith only [M.rw₁,M.rw₃,M.front_lower,M.front_rises le_rfl M.wm,
    M.middle_transport,ht,M.paired_logs]

theorem odd_project :
    M.pr M.o - M.pr M.W < M.pr M.N - M.pr M.L := by
  have hp := sub_pos.mpr M.aL
  have hw := sub_pos.mpr M.aW
  have hn := sub_pos.mpr M.aN
  have hc := sub_pos.mpr M.ao
  have hb := M.beam_pos
  rw [M.pr_gap M.aW M.ao,M.pr_gap M.aL M.aN,
    div_lt_div_iff₀ (mul_pos hw hc) (mul_pos hp hn)]
  have hs : (M.o-M.W)*(M.L-M.a) < (M.N-M.L)*(M.W-M.a) := by
    linarith only [M.paired]
  have hh := mul_lt_mul_of_pos_right hs (mul_pos hb hn)
  have hg := mul_pos (mul_pos (sub_pos.mpr M.LN) hw)
    (mul_pos hb (sub_pos.mpr (M.NW.trans M.Wo)))
  linarith only [hh,hg]

end
end SPR.N9.LastSeven.Face
