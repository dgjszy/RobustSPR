import SPR.N8.Tail66.Width

/-!
# An upper bound on the last interpolation distance from the ordinary cubic
-/

namespace SPR.N8.Triple

open Polynomial

noncomputable section

open Five Five.Interp Middle

variable {B : Data} (I : Interp B)

theorem width :
    (1 - I.ζ) * B.v ^ 2 < (B.y - B.v) ^ 2 := by
  linarith only [Tail66.proportion I,mul_pos (sub_pos.mpr B.vy) (sub_pos.mpr B.xy),
    mul_nonneg (sub_nonneg.mpr I.z1) (add_nonneg (mul_pos B.upos B.vpos).le (sq_nonneg B.u))]

theorem second :
    B.D.coeff 2 = I.ω * (I.ζ * (I.Ω + B.u + B.v) - (I.β + B.x + B.y)) := by
  have he (t : ℝ) := (SPR.N7.eval_width_degree_three B.dd t).symm.trans (I.gap t)
  simp only [Layout.U,Layout.V] at he
  linarith only [he 0,he 1,he (-1)]

theorem cap : I.ζ * (I.Ω - B.v) * B.v ≤ 2 * (B.y - B.v) * B.v + 4 * (B.y - B.v) ^ 2 := by
  have hv := B.vpos
  have hy := sub_pos.mpr B.vy
  have he : B.D.coeff 2*B.v ≤ I.ω*(B.y-B.v)^2 := by
    have h := (SPR.N7.eval_width_degree_three B.dd B.v).symm.trans (I.gap B.v)
    unfold Layout.U Layout.V at h
    apply le_of_mul_le_mul_right _ hv
    linarith only [h,B.dw.coeff 0,mul_nonneg (B.dw.coeff 1) hv.le,
      mul_nonneg (B.dw.coeff 3) (pow_nonneg hv.le 3),
      mul_pos (mul_pos I.wp (sub_pos.mpr I.bv)) (mul_pos hy (sub_pos.mpr B.xy)),
      mul_pos (mul_pos I.wp I.bp) (sq_pos_of_pos hy)]
  rw [second] at he
  have hl := le_of_mul_le_mul_left (by
    rw [← mul_assoc]
    exact he : I.ω*((I.ζ*(I.Ω+B.u+B.v)-(I.β+B.x+B.y))*B.v) ≤ I.ω*(B.y-B.v)^2) I.wp
  linarith only [hl,width I,mul_pos (sub_pos.mpr I.bu) hv,
    mul_nonneg (sub_nonneg.mpr I.z1) (mul_pos (sub_pos.mpr B.uv) hv).le,
    mul_pos (sub_pos.mpr B.xy) hv]

end
end SPR.N8.Triple
