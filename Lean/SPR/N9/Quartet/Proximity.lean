import SPR.N9.Quartet.Height

/-!
# Two actual distances and the root factor in the value estimate
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Shape

variable {L : Frame} [L.Active] {I : Plot L} {P : Bridge I} {K : Remainder P} (F : Shape K)


theorem hpos : 0 < L.h := L.ypos.trans L.yh

include I in
theorem closer : 2 * L.y * (L.m - L.h) < L.h * (L.m - L.y) := by
  have hm := L.mpos
  have hh := sub_pos.mpr L.hm
  have hy := sub_pos.mpr L.ym
  have hn := div_le_div_of_nonneg_right (sub_le_self (1:ℝ) L.eta_pos) hm.le
  have he := (I.height_lower.trans_le (add_le_add_left hn _))
  unfold Frame.height at he
  field_simp at he
  linarith only [he]

include F

theorem short_root : 2 * L.l * (L.m - L.h) < L.h * L.m := by
  have hc := (div_lt_div_iff₀ L.ypos L.lp).mp F.outer
  apply lt_of_mul_lt_mul_left _ L.ypos.le
  linarith only [mul_lt_mul_of_pos_right (closer (I := I)) L.lp,
    mul_lt_mul_of_pos_left hc (hpos (L := L))]

theorem large_root : 4 * (L.m - L.h) < L.h := by
  apply lt_of_mul_lt_mul_left _ L.ypos.le
  linarith only [(closer (I := I)),mul_lt_mul_of_pos_right F.third (hpos (L := L))]

theorem floor_height : 5 < L.m * L.height L.m := by
  rw [Frame.height,← mul_div_assoc,lt_div_iff₀ (sub_pos.mpr L.hm)]
  linarith only [F.large_root]

end Shape

end
end SPR.N9.Quartet

