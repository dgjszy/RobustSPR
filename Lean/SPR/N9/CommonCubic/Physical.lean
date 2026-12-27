import SPR.N9.CommonCubic.Split

/-!
# Equation (2350) with both opposite contacts on their original axes
-/
namespace SPR.N9.CommonCubic
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SecantPins
open Terminal.Frame
variable (C : Layout)

theorem preserved :
    travel C * factor C * lowF C < (C.F false).eval C.x := by
  have ht := vx C
  have ha := sub_lt_sub_right ht C.α
  have hy := sub_pos.mpr (C.xk.trans C.kY)
  have ho := sub_lt_sub_left C.xk C.O
  have h₁ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right ha hy) (sub_pos.mpr (kO C))
  have h₂ := mul_lt_mul_of_pos_left ho (mul_pos (sub_pos.mpr ((αv C).trans ht)) hy)
  have hp : factor C * (C.Y-C.k) = C.Y-C.x := by
    rw [factor,add_mul,div_mul_cancel₀ _ (sub_pos.mpr C.kY).ne']
    ring
  have he : factor C * lowF C =
      C.lead true false * ((C.v-C.α)*(C.Y-C.x)*(C.O-C.k)) := by
    rw [← hp,lowF]
    ring
  have hb : factor C * lowF C < Fbar C C.x := by
    rw [he,Fbar]
    linarith only [mul_lt_mul_of_pos_left (h₁.trans h₂) (C.lead_pos true false)]
  rw [F_at,mul_assoc]
  exact (mul_lt_mul_of_pos_right (sub_lt_sub_left (iv C) C.x)
    (mul_pos (raised C) (f_low C))).trans
    (mul_lt_mul_of_pos_left hb (sub_pos.mpr ((iv C).trans ht)))

theorem upper :
    ratioD C * (C.H true).eval C.x < travel C * factor C * maximum C * highH C := by
  have h := ((true_high C).1.trans (true_high C).2)
  apply (mul_lt_mul_of_pos_left (true_tilt C) (ratioD_pos C)).trans
  rw [mul_left_comm,mul_comm (highH C)]
  exact mul_lt_mul_of_pos_right (sharp C) h

theorem bound :
    frame C C.x * (C.F false).eval C.x * (-(C.H false).eval C.v) <
      grow C C.c C.x * (travel C * factor C) *
        ((C.F false).eval C.v * maximum C * highH C) := by
  rw [cross_eq]
  have hc := growing C (cv C) (vx C)
  have hj : fall C C.j C.x < 1 := sub_lt_self _ (mul_pos (travel_pos C) (right_pos (vj C)))
  have h₁ := mul_lt_of_lt_one_right (mul_pos hc (ratioD_pos C)) hj
  apply (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h₁ (Fv_pos C)) (true_high C).1).trans
  linarith only [mul_lt_mul_of_pos_left (upper C) (mul_pos (Fv_pos C) hc)]

/-- The estimate also covers a nonpositive retained lower bound. -/
theorem physical :
    retained C * lowF C * (-(C.H false).eval C.v) <
      (C.F false).eval C.v * maximum C * highH C := by
  have ht := mul_pos (travel_pos C) (raised C)
  rcases le_or_gt (retained C) 0 with h|h
  · have hh := mul_pos (ratioD_pos C) (true_high C).1
    have hH := (true_high C).1.trans (true_high C).2
    have hu := pos_of_mul_pos_left (hh.trans (upper C)) hH.le
    have hk := pos_of_mul_pos_right hu ht.le
    exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg h (f_low C).le) (Hv C).le)
      (mul_pos (mul_pos (Fv_pos C) hk) hH)
  have hc := growing C (cv C) (vx C)
  apply lt_of_mul_lt_mul_left _ (mul_pos hc ht).le
  apply lt_trans _ (bound C)
  have hl := (mul_lt_mul_of_pos_right (weak_lower C h) (mul_pos ht (f_low C))).trans
    (mul_lt_mul_of_pos_left (preserved C) ((mul_pos hc h).trans (weak_lower C h)))
  linarith only [mul_lt_mul_of_pos_right hl (Hv C)]

end
end SPR.N9.CommonCubic
