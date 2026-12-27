import SPR.N8.Five.Ordinary

/-!
# Combining the zeroth and third coefficients of the odd width
-/

namespace SPR.N8.Tail66

open Polynomial

noncomputable section

open Five Five.Interp Middle

variable {B : Data} (I : Interp B)

theorem cubic : B.D.coeff 3 = I.ω * (1 - I.ζ) := by
  have h (t : ℝ) := (SPR.N7.eval_width_degree_three B.dd t).symm.trans (I.gap t)
  simp only [Layout.U,Layout.V] at h
  linarith only [h 0,h 1,h (-1),h 2]

theorem endpoints :
    I.ζ * I.Ω * B.u * B.v - I.β * B.x * B.y + (1 - I.ζ) * B.v ^ 3 ≤
      (B.v - I.β) * (B.x - B.v) * (B.y - B.v) := by
  have hv := SPR.N7.eval_width_degree_three B.dd B.v
  have h := I.gap 0
  rw [SPR.N7.eval_width_degree_three B.dd 0] at h
  have hh := I.gap B.v
  rw [cubic I] at hv
  unfold Layout.U Layout.V at h hh
  apply le_of_mul_le_mul_left _ I.wp
  linarith only [h,hh,hv,mul_nonneg (B.dw.coeff 1) B.vpos.le,
    mul_nonneg (B.dw.coeff 2) (sq_nonneg B.v)]

theorem proportion :
    (1 - I.ζ) * (B.v ^ 2 + B.u * B.v + B.u ^ 2) ≤ (B.y - B.v) * (B.x - B.v) := by
  have h (t : ℝ) := (SPR.N7.eval_width_degree_three B.dd t).symm.trans (I.gap t)
  simp only [cubic I,Layout.U,Layout.V] at h
  apply le_of_mul_le_mul_left _ (mul_pos I.wp (sub_pos.mpr B.uv))
  have h₁ := mul_nonneg (B.dw.coeff 1) (sub_pos.mpr B.uv).le
  have h₂ := mul_nonneg (B.dw.coeff 2)
    (sub_nonneg.mpr (pow_le_pow_left₀ B.upos.le B.uv.le 2))
  have h₃ := mul_pos (mul_pos (mul_pos I.wp (sub_pos.mpr B.uv)) (sub_pos.mpr I.bu))
    (show 0 < (B.x-B.v)+(B.y-B.v)+(B.v-B.u) by linarith only [B.vx,B.vy,B.uv])
  linarith only [h₁,h₂,h₃,h B.u,h B.v]

end
end SPR.N8.Tail66
