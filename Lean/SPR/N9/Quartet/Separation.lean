import SPR.N9.Quartet.Weighted

/-!
# A three-term square controls the full sum of the four locations
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Plot

variable {L : Frame} [L.Active] (I : Plot L)


theorem distance : (L.m - L.v) * I.q * I.total < L.m * (1 + (L.p - L.v) * I.q) ^ 2 := by
  have he := mul_lt_mul_of_pos_left I.sum_low (sub_pos.mpr L.vm)
  have hx : L.m * (1 + (L.p - L.v) * I.q) ^ 2 - (L.m - L.v) * (1 + 2 * (L.p + L.v) * I.q) =
      L.v * (1 - (L.p - L.v) * I.q) ^ 2 + 4 * L.v * I.q +
        (L.m - L.v) * ((L.p - L.v) * I.q) ^ 2 := by
    rw [show L.p = L.m + 1 from L.step]
    ring
  have hv := L.vpos
  have hs := sub_pos.mpr L.vm
  have hq := I.qp
  linarith only [he,hx,mul_pos hv hq,mul_nonneg hv.le (sq_nonneg (1 - (L.p - L.v) * I.q)),
    mul_nonneg hs.le (sq_nonneg ((L.p - L.v) * I.q))]

theorem middle_step (L : Frame) [L.Active] : (L.m - L.v) * L.p < L.m * (L.p - L.v) := by
  linarith only [mul_pos L.vpos (sub_pos.mpr L.mp)]

theorem far_step : (L.m - L.v) * (1 + L.p * I.j) < L.m * (1 + (L.p - L.v) * I.j) := by
  linarith only [L.vpos,mul_lt_mul_of_pos_right (middle_step L) I.jp]

theorem j_step : (L.m - L.v) * (1 + 4 * L.v * I.j) < L.m := by
  have hh : 4 * (L.m - L.v) * I.j < 1 :=
    lt_trans (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
      (sub_lt_sub_right L.mp _) (by norm_num : (0:ℝ) < 4)) I.jp) I.tiny
  linarith only [mul_lt_mul_of_pos_left hh L.vpos]

theorem early_U (L : Frame) [L.Active] : L.U L.m < L.m * (L.m - L.v) :=
  mul_lt_mul_of_pos_right (sub_lt_self _ L.up) (sub_pos.mpr L.vm)

theorem late_U (L : Frame) [L.Active] : L.U L.p < L.p * (L.p - L.v) :=
  mul_lt_mul_of_pos_right (sub_lt_self _ L.up) (sub_pos.mpr L.vp)

end Plot

end
end SPR.N9.Quartet

