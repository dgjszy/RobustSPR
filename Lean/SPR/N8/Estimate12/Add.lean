import SPR.N8.Estimate12.Value

/-!
# Eliminating the common weak root using positive multipliers
-/

namespace SPR.N8.Estimate12

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem amount_v :
    R.τ * (R.h - R.v) * (1 - R.v) < R.price * R.h * R.cover * ((R.d - R.v) / R.d) := by
  rw [H.value_v]
  have a : 1 < (R.v - R.i) / (R.v - R.A) :=
    (one_lt_div (sub_pos.mpr H.Av)).mpr (sub_lt_sub_left H.iA _)
  have b : 1 - R.v < (R.Y - R.v) / R.Y := by
    rw [lt_div_iff₀ H.Yp]
    linarith only [mul_pos H.vp (sub_pos.mpr H.Y1)]
  have c : 1 < (R.O - R.v) * R.N / ((R.N - R.v) * R.O) := by
    rw [one_lt_div (mul_pos (sub_pos.mpr H.vN) H.Op)]
    linarith only [mul_pos H.vp (sub_pos.mpr H.NO)]
  have hp := mul_pos H.τp (sub_pos.mpr H.vh)
  have ht := lt_mul_of_one_lt_right hp H.u1
  have hu := lt_mul_of_one_lt_right (hp.trans ht) a
  have hv := mul_lt_mul_of_pos (ht.trans hu) b hp (H.v1'.trans b)
  have hw := lt_mul_of_one_lt_right ((mul_pos hp H.v1').trans hv) c
  exact (hv.trans hw).trans (lt_mul_of_one_lt_right
    ((mul_pos hp H.v1').trans (hv.trans hw)) H.cover_v)

theorem amount_x :
    R.weight * R.segment R.x < R.v * (R.price * R.h * R.cover) * ((R.x - R.d) / R.d) := by
  rw [H.value_x, Frame.segment, ← mul_assoc]
  have b : 1 < (R.Y - R.x) / (R.Y * (1 - R.x)) := by
    rw [one_lt_div (mul_pos H.Yp H.x1')]
    linarith only [mul_pos H.xp (sub_pos.mpr H.Y1)]
  have c : 1 - R.x * R.base.s < (R.O - R.x) / R.O := by
    change 1 - R.x * (1 / R.δ) < _
    have ho := H.Op
    have hd := H.δp
    field_simp
    linarith only [mul_pos H.xp (sub_pos.mpr H.δO)]
  have hp := mul_pos H.weight_pos
    (div_pos (mul_pos H.np (sub_pos.mpr H.xh)) (sub_pos.mpr H.xn))
  have ht := lt_mul_of_one_lt_right hp H.w1
  have hu := lt_mul_of_one_lt_right (hp.trans ht) b
  have hv := mul_lt_mul_of_pos (ht.trans hu) c hp ((sub_pos.mpr H.xs).trans c)
  exact hv.trans (lt_mul_of_one_lt_right ((mul_pos hp (sub_pos.mpr H.xs)).trans hv) H.cover_x)

/-- The coefficients x and v eliminate d exactly, with no division by x−d. -/
theorem combined :
    R.x * (R.τ * (R.h - R.v) * (1 - R.v)) + R.weight * R.segment R.x <
      (R.x - R.v) * (R.price * R.h * R.cover) := by
  refine (add_lt_add (mul_lt_mul_of_pos_left H.amount_v H.xp) H.amount_x).trans_eq ?_
  have hd := H.dp
  field_simp
  ring

end Valid

end
end SPR.N8.Estimate12
