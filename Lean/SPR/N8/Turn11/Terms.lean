import SPR.N8.Turn11.Cost

/-!
# Two common discounts for the fifth and sixth prices
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Frame

variable (R : Frame)

def turnR := 9 + 6 * R.w - 2 * R.w ^ 2
def turnA := 9 / R.turnR
def turnF := R.w * (2 - R.w)
def turnL := 14 - 4 * R.turnF
def turnZ := R.C * (14 * R.U₀ + R.turnF * (1 - R.U₀))

end Frame

namespace Tilt

variable {R : Frame} (D : Tilt R)
include D

theorem R_gt : 9 < R.turnR := by
  unfold Frame.turnR
  linarith only [D.H.wp, mul_lt_mul_of_pos_left D.H.w1 D.H.wp]

theorem Rp : 0 < R.turnR := lt_trans (by norm_num) D.R_gt

theorem R_max : R.turnR ≤ 13 := by
  unfold Frame.turnR
  linarith only [D.H.w1, sq_nonneg (1 - R.w)]

theorem Ap : 0 < R.turnA := div_pos (by norm_num) D.Rp

theorem L_pos : 0 < R.turnL := by
  unfold Frame.turnL Frame.turnF
  linarith only [D.H.w1, mul_lt_mul_of_pos_left (sub_lt_self 2 D.H.wp) D.H.wp]

theorem F_pos : 0 < R.turnF := mul_pos D.H.wp (by linarith only [D.H.w1])

theorem Z_pos : 0 < R.turnZ := mul_pos D.H.Cp (add_pos (mul_pos (by norm_num) D.H.Upos)
  (mul_pos D.F_pos (sub_pos.mpr D.H.U1)))

theorem short_add (hc : R.C ≤ 4 / 5) : 1 ≤ R.turnA + R.turnA * R.tA := by
  have h := D.H.tA_bound (by linarith only [hc])
  have hr := D.Rp
  unfold Frame.turnA
  field_simp
  linarith only [D.R_max, h]

theorem long_cover (hc : 4 / 5 ≤ R.C) : 1 / 2 * (D.scale * D.cost) ≤ 1 := by
  have hq : 9 / 5 ≤ R.q := by linarith only [hc, R.δ_eq, D.H.dq]
  have he : D.scale ≤ 1 + (5 / 6) / (9 / 5) := by
    apply D.scale_bound.trans
    exact add_le_add_right (div_le_div₀ (by norm_num) D.M_max.le (by norm_num) hq) _
  have h := mul_le_mul he D.cost_long D.cost_pos.le (D.scale_pos.trans_le he).le
  linarith only [h]

theorem short_cover (hc : R.C ≤ 4 / 5) : R.turnA * (D.scale * D.cost) ≤ 1 := by
  have hh : D.scale ≤ 1 + R.C / (2 * R.q) := by
    apply D.scale_bound.trans
    have hp := D.H.qp
    field_simp
    linarith only [D.M_half]
  have h := mul_le_mul hh (D.cost_short hc) D.cost_pos.le (D.scale_pos.trans_le hh).le
  apply (mul_le_mul_of_nonneg_left h D.Ap.le).trans
  have he : 8 * R.q * R.w + 3 * R.C ≤ 18 := by linarith only [D.wq, hc, D.H.w1]
  have hp := D.H.qp
  have hr := D.Rp
  unfold Frame.turnA
  field_simp
  unfold Frame.turnR
  linarith only [D.wq, mul_le_mul_of_nonneg_right he D.H.wp.le]

end Tilt

end
end SPR.N8.Tail33
