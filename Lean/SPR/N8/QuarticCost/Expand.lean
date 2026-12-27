import SPR.N8.QuarticCost.Quote

/-!
# Expansion around the lower threshold for Z
-/

namespace SPR.N8.QuarticCost

open Polynomial

noncomputable section

open Triple

namespace Quote

variable {W : Window} (Q : Quote W)

def w (W : Window) := (W.Z-W.H)/W.L

theorem vp (W : Window) : 0 < W.v := sub_pos.mpr (W.om.trans W.mz)
theorem xn (W : Window) : 0 ≤ W.x := sub_nonneg.mpr W.op
theorem bo (W : Window) : W.b * W.O = W.x * W.v := div_mul_cancel₀ _ W.po.ne'
theorem y (W : Window) : W.Y = W.P + W.Z - W.O + W.b := by
  apply mul_right_cancel₀ W.po.ne'
  have h := bo W
  unfold Window.x Window.v at h
  linarith only [W.product,h]

include Q in
theorem wp : 0 < w W := div_pos (sub_pos.mpr Q.late) (lp W)

theorem wv (W : Window) : W.v = W.L * (1 + w W) := by
  unfold w
  rw [mul_add,mul_div_cancel₀ _ (lp W).ne']
  unfold Window.v Window.L
  ring

theorem rp : 0 < Q.r := W.rp.trans_le Q.lo

theorem expand :
    bound W Q.r = main W Q.r + slope W Q.r * W.L * w W + (1 - Q.r) * W.b + slope W Q.r * W.x := by
  unfold bound main slope w
  rw [y,mul_assoc _ W.L,mul_div_cancel₀ _ (lp W).ne']
  unfold Window.x
  ring

theorem weaken {r : ℝ} (h : r ≤ 1) :
    bound W r ≤ base W.a W.J W.M W.T W.z W.P W.Z r := by
  unfold bound base
  linarith only [mul_le_mul_of_nonneg_left W.bound (sub_nonneg.mpr h)]

theorem segment {a b k y : ℝ} (ha : 0 < a) (hy : y ≤ k)
    (hy' : 0 ≤ y) (hb : 0 < a + k * b) : 0 < a + y * b := by
  rcases le_total b 0 with hh|hh
  · linarith only [mul_le_mul_of_nonpos_right hy hh,hb]
  · exact add_pos_of_pos_of_nonneg ha (mul_nonneg hy' hh)

end Quote

end
end SPR.N8.QuarticCost
