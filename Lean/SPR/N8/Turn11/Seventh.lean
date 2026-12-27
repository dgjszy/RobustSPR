import SPR.N8.Tilt11.Frame

/-!
# A direct uniform lower bound on the seventh price
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem seventh_unit : 1 ≤ R.y / (R.y + R.m - R.s) * ((R.y - 1 + R.m) / (R.y - 1)) := by
  have hy := sub_pos.mpr H.y1
  have hm := H.ym
  field_simp
  linarith only [H.mp, mul_pos hy H.sp]

theorem seventh_floor : R.n / R.δ < R.priceY := by
  have h : 1 < (R.δ - R.y) / (R.p - R.y) :=
    (one_lt_div (sub_pos.mpr H.yp')).mpr (sub_lt_sub_right H.pδ _)
  have ha := H.seventh_gain
  rw [mul_assoc] at ha
  have he := (div_lt_div_of_pos_right (lt_add_of_pos_right R.n H.sp) H.δp).trans_le
    (le_mul_of_one_le_right (div_pos (add_pos H.np H.sp) H.δp).le H.seventh_unit)
  exact (he.trans ha).trans (lt_mul_of_one_lt_right
    ((div_pos H.np H.δp).trans (he.trans ha)) h)

end Valid

end
end SPR.N8.Tail33
