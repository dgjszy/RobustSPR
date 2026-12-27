import SPR.N8.QuarticCost.Quote

/-!
# A very small first gap cannot reach the harmful threshold
-/

namespace SPR.N8.QuarticCost

open Polynomial

noncomputable section

open Triple

variable (W : Window)

theorem lower (h : W.H < W.Z) (hj : 7 / 5 * (1 + W.a) ≤ 1 + W.J)
    (hm : 7 / 4 * (1 + W.a) ≤ 1 + W.M) (hc : W.b ≤ 2 * (1 + W.O)) :
    1 / 16 ≤ W.a := by
  by_contra! ha
  have hy := pow_lt_pow_left₀ ha W.ap.le (by decide : 2 ≠ 0)
  have hz : 3/4 < W.z := by linarith only [W.width,hy]
  have ho : W.O < 1/5 := by
    linarith only [mul_lt_mul_of_pos_right hz W.po,W.upper,ha,hy]
  have ho' : W.O < 3/20 := by
    have hp : 63/64 < W.z := by linarith only [W.width,hy]
    linarith only [mul_lt_mul_of_pos_right hp W.po,W.upper,ha,hy]
  unfold Window.b Window.x Window.v at hc
  rw [div_le_iff₀ W.po] at hc
  unfold Window.H at h
  have hp : 1/4 < W.P-W.O := by linarith only [W.ap,hj,W.jp,ho']
  have hv : 11/4 < W.Z-W.O := by linarith only [W.ap,hj,hm,h,ho']
  linarith only [hc,mul_lt_mul hp hv.le (by norm_num) (sub_nonneg.mpr W.op),
    mul_lt_mul_of_pos_right ho W.po,ho]

theorem lowerZ : (W.a + 2) / (W.M + 2) ≤ W.z := by
  rw [div_le_iff₀ (by have := W.pm; positivity)]
  linarith only [W.spanM]

theorem rate (hm : 3 / 4 ≤ W.M) :
    0 < S W.M W.z (7 / 5) := by
  unfold S
  rcases le_total (3/4) W.z with h|h
  · linarith only [h,mul_le_mul_of_nonneg_left hm W.zp.le]
  · linarith only [h,W.spanM,W.ap]

end
end SPR.N8.QuarticCost
