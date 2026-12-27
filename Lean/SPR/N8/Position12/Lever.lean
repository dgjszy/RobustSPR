import SPR.N8.Position12.Secant

/-!
# Lowering the seventh contact without discarding the displacement
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

open Frame

theorem far_span (h : R.Angular) : (R.p - R.v) * (R.q - R.v) < (R.n - R.v) * (R.l - R.v) :=
  (H.exactTest h).pole_distance H (H.exact_p h) (H.exact_q h) H.gn.le

theorem price_lever (h : R.Angular) :
    (R.y - R.h) * R.priceY / (R.q - R.n) <
      (R.h - R.v) * (R.n - R.v) / ((R.p - R.v) * (R.q - R.v)) := by
  let T := H.exactTest h
  have hv : T.Z < R.n - R.v :=
    (sub_lt_self _ (T.Vp H)).trans (sub_lt_sub_right H.gn _)
  have h₀ : R.y - R.γ + T.J R.y > R.priceY * (R.p - R.y) :=
    (H.exact_y h).trans (lt_add_of_pos_left _ (sub_pos.mpr H.γy))
  have h₁ := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h₀ (sub_pos.mpr H.hy))
    (mul_pos (sub_pos.mpr H.yp') (sub_pos.mpr H.yq))
  have h₂ : (R.y - R.h) * R.priceY / (R.q - R.y) < T.item R.y := by
    rw [← mul_assoc, mul_comm (R.p - R.y), mul_div_mul_right _ _ (sub_pos.mpr H.yp').ne'] at h₁
    unfold Test.item
    rw [show T.e = R.γ from rfl, ← neg_sub R.y R.h,
      show R.γ - R.y - T.J R.y = -(R.y - R.γ + T.J R.y) by ring, neg_mul_neg]
    rwa [mul_comm (R.q - R.y)] at h₁
  have h₃ := T.compare H (H.v1.trans H.y1) H.yp' H.hy.ne
  apply lt_trans (div_lt_div_of_pos_left (mul_pos (sub_pos.mpr H.hy) H.priceY_pos)
    (sub_pos.mpr H.yq) (sub_lt_sub_left H.ny R.q))
  exact (h₂.trans h₃).trans (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left hv (sub_pos.mpr H.vh))
    (mul_pos (sub_pos.mpr H.vp') (sub_pos.mpr H.vq)))

theorem lower_nk :
    R.g * ((R.n - R.v) / (R.n - R.k)) < (R.y - R.h) * ((R.y - R.A) / (R.y - R.k)) := by
  have hn := sub_pos.mpr H.kn
  have hy := sub_pos.mpr H.ky
  have he := sub_pos.mpr (H.A1.trans H.k1)
  apply lt_trans (mul_lt_mul_of_pos_left
    (div_lt_div_of_pos_right (sub_lt_sub_left H.Av R.n) hn) H.gp)
  unfold g
  field_simp
  linarith only [mul_pos (sub_pos.mpr H.ny)
    (add_pos (mul_pos hn hy) (mul_pos he (sub_pos.mpr H.kh)))]

end Valid

end
end SPR.N8.Tail33
