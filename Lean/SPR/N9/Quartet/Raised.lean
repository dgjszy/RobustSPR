import SPR.N9.Quartet.Short
import SPR.N9.Quartet.Ratio

/-!
# The stronger gain estimate for small m
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Remainder

variable {L : Frame} [L.Active] {I : Plot L} {P : Bridge I} (K : Remainder P)


theorem room (R : Roots P) (hm : L.m ≤ 2) : (1 + L.p * I.j) * I.g₀ < R.loss := by
  have h : 3 * I.j / 4 < I.j / (1 + (L.p - L.v) * I.j) := by
    have hp := mul_pos (sub_pos.mpr L.vp) I.jp
    rw [lt_div_iff₀ (add_pos zero_lt_one hp)]
    linarith only [mul_lt_mul_of_pos_left I.tiny I.jp,I.jp]
  rw [show I.j / (1 + (L.p - L.v) * I.j) = 1 / (I.W - L.v) from Plot.convert_pole I.pW] at h
  linarith only [h,R.higher,mul_lt_mul_of_pos_right (I.g₀_short hm) I.jp]

theorem sharp_ratio (hm : L.m ≤ 2) :
    8 * L.p ^ 3 * I.q * I.defect < K.gainRatio * L.m * (8 + 17 * L.p * I.q) := by
  obtain ⟨R⟩ := P.roots
  have ht := sub_pos.mpr L.vp
  have hp := L.pp
  have hh : L.p ^ 2 * I.defect * (L.p - L.v) < K.gainRatio * (L.m - L.v) * I.total := by
    apply lt_of_mul_lt_mul_right _ (mul_pos
      (add_pos zero_lt_one (mul_pos hp I.jp)) I.gpos).le
    linarith only [K.down_ratio R,mul_lt_mul_of_pos_left (room R hm)
      (mul_pos (mul_pos (sq_pos_of_pos hp) I.defect_pos) ht)]
  have he : 8 * L.p * I.q * (L.m - L.v) * I.total < L.m * (L.p - L.v) * (8 + 17 * L.p * I.q) := by
    linarith only [mul_lt_mul_of_pos_left I.sum_low (mul_pos hp (sub_pos.mpr L.vm)),
      Plot.middle_step L,mul_le_mul_of_nonneg_right (Plot.ratio_short hm) (mul_pos hp I.qp).le]
  apply lt_of_mul_lt_mul_right _ ht.le
  linarith only [mul_lt_mul_of_pos_left he K.pos_ratio,mul_lt_mul_of_pos_right hh (mul_pos hp I.qp)]

end Remainder

end
end SPR.N9.Quartet

