import SPR.N8.Tail66.Width

/-!
# The common price for the constant and cubic monomials
-/

namespace SPR.N8.Tail66

open Polynomial

noncomputable section

open Five Five.Interp Middle

variable {B : Data} (I : Interp B)

theorem combine (hb : B.v < 2 * I.β) (ha : B.y < 2 * B.v) :
    I.Ω * B.u * B.v * B.v ^ 2 ≤ I.β * B.x * B.y * (B.v ^ 2 + (B.y - B.v) ^ 2) := by
  let z := I.ζ*I.Ω*B.u*B.v-I.β*B.x*B.y
  have hz : 0 ≤ z := by
    apply nonneg_of_mul_nonneg_right _ I.wp
    have he := I.gap 0
    rw [SPR.N7.eval_width_degree_three B.dd 0,Layout.U,Layout.V] at he
    unfold z
    linarith only [he,B.dw.coeff 0]
  have hp := B.vpos
  have hx := mul_pos (mul_pos I.bp B.xpos) B.ypos
  have he : B.v^3 ≤ 2*(I.β*B.x*B.y) := by
    rw [show B.v^3 = B.v*B.v*B.v by ring,← mul_assoc,← mul_assoc]
    exact mul_le_mul (mul_le_mul hb.le B.vx.le hp.le (hp.trans hb).le)
      B.vy.le hp.le (mul_pos (hp.trans hb) B.xpos).le
  have hf : (B.y-B.v)^2 ≤ B.v^2 := by
    exact pow_le_pow_left₀ (sub_pos.mpr B.vy).le (by linarith only [ha]) 2
  have hh : 2*(z+(1-I.ζ)*B.v^3) ≤ B.v*(B.y-B.v)^2 := by
    unfold z
    linarith only [endpoints I,
      mul_le_mul_of_nonneg_right (show 2*(B.v-I.β) ≤ B.v by linarith only [hb])
        (mul_pos (sub_pos.mpr B.vx) (sub_pos.mpr B.vy)).le,
      mul_pos (mul_pos hp (sub_pos.mpr B.vy)) (sub_pos.mpr B.xy)]
  have hh' := mul_le_mul_of_nonneg_right he hz
  unfold z at hh' hh
  apply le_of_mul_le_mul_left _ (mul_pos I.zp hp)
  linarith only [hh',mul_le_mul_of_nonneg_right hh hx.le,
    mul_le_mul_of_nonneg_right hf
      (mul_nonneg (mul_pos hx hp).le (sub_nonneg.mpr I.z1))]

end
end SPR.N8.Tail66
