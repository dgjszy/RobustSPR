import SPR.N8.Long33.Secant

/-!
# The strict intercept from the final two heights
-/

namespace SPR.N8.Tail33

noncomputable section

open Lane33

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem secant_bound (h : R.Steep) :
    (R.p - R.γ) * (R.q + R.τ) * R.slope < (R.γ + R.τ) * (R.M R.p - R.Y / R.γ) := by
  have hs := H.fall h
  have hp := sub_pos.mpr H.γpt
  have hq := sub_pos.mpr H.γq
  have hy := H.Yp
  have hg := H.γp
  unfold Frame.height at hs
  rw [sub_eq_iff_eq_add.mp H.secant] at hs
  field_simp at hs
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr H.pq).le
  field_simp
  linarith only [hs]

theorem intercept_bound (h : R.Steep) : R.Y / R.γ < R.intercept := by
  have ha : R.angle * (R.γ + R.τ) < (R.p - R.γ) * (R.q + R.τ) := by
    have hn := add_pos_of_pos_of_nonneg H.np H.τp
    rw [Frame.angle, div_mul_eq_mul_div, div_lt_iff₀ hn]
    linarith only [mul_pos (sub_pos.mpr H.gn) (mul_pos
      (add_pos_of_pos_of_nonneg H.pp H.τp) (add_pos_of_pos_of_nonneg H.qp H.τp))]
  unfold Frame.intercept
  apply lt_of_mul_lt_mul_left _ (add_nonneg H.γp.le H.τp)
  linarith only [H.secant_bound h, mul_lt_mul_of_pos_right ha H.slope_pos]

theorem intercept_gt (h : R.Steep) : 1 / R.n < R.intercept :=
  (div_lt_div₀ H.Y1 H.gn.le H.Yp.le H.γp).trans (H.intercept_bound h)

end Valid

end
end SPR.N8.Tail33
