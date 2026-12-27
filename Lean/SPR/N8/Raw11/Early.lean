import SPR.N8.Raw11.Prices
import SPR.N8.Raw11.Ratio

/-!
# Early inequalities with the common physical gain
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

theorem J_mono (h : First B) : B.J B.b < B.J B.a := by
  have hp : 0 < B.J B.b :=
    div_pos (mul_pos (mul_pos (sub_pos.mpr (H.ra.trans H.ab)) (sub_pos.mpr H.bs))
      (sub_pos.mpr (h.bc.trans H.cp))) (mul_pos H.bp (sub_pos.mpr h.bc))
  have hu : B.g < B.J B.a * B.farJ B.a := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr H.ar).le
    rw [← H.contact_J H.ap H.ac H.atA]
    exact mul_lt_mul_of_pos_right (sub_lt_sub_right H.re _) H.gp
  have hv : B.J B.b * B.farJ B.b < B.g := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr (H.re.trans h.eb)).le
    linarith only [H.contact_J H.bp h.bc h.atB, mul_pos (sub_pos.mpr H.re) H.gp]
  exact lt_of_mul_lt_mul_right ((mul_lt_mul_of_pos_left H.farJ_lt hp).trans
    (hv.trans hu)) (H.farJ_pos H.ai).le

theorem gain_cost (h : First B) :
    B.c * B.η * (B.i - B.π + B.shift) < B.r * B.s * B.i := by
  have ha := mul_lt_mul_of_pos_right H.π_budget (add_pos (sub_pos.mpr H.pi) H.shift_pos)
  have hb := mul_lt_mul_of_pos_left H.first_fraction
    (mul_pos (sub_pos.mpr H.zr) (sub_pos.mpr H.zs))
  simp only [h.zero, sub_zero] at ha hb
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr (H.pi.trans H.iY)).le
  linarith only [ha, hb]

theorem beta_pos : 0 < B.G / B.W B.ξ := div_pos H.Gp (H.W_pos H.ξi.le)

theorem beta_cost (h : First B) :
    B.G / B.W B.ξ * B.c * B.a * (B.i - B.a) < B.r * B.s * B.i := by
  have hx := H.move_first H.zξ H.ξi.le
  simp only [h.zero, sub_zero] at hx
  have hi : B.i - B.η < B.Y - B.ξ := by
    have ht := H.ik_shift
    unfold Frame.shift at ht
    linarith only [ht, H.kY]
  have ha : B.a * (B.i - B.a) < B.η * (B.i - B.η) := by
    have hv : 0 < B.i - B.a - B.η := by linarith only [H.sum_lt, H.ar, H.ex, H.xp]
    linarith only [mul_pos (sub_pos.mpr H.aη) hv]
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr (H.ξi.trans H.iY)).le
  have he := mul_pos (sub_pos.mpr hi) H.ηp
  unfold Frame.shift at hx
  linarith only [mul_lt_mul_of_pos_right hx (sub_pos.mpr H.ηi),
    mul_pos (mul_pos H.rp H.sp) he,
    mul_lt_mul_of_pos_left ha (mul_pos (mul_pos H.beta_pos H.cpos)
      (sub_pos.mpr (H.ξi.trans H.iY)))]

end Valid

end
end SPR.N8.Data33
