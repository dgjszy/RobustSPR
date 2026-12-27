import SPR.N8.Estimate12.Factor

/-!
# The two exact contributions to the price
-/

namespace SPR.N8.Estimate12

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem value {t : ℝ} (ht : t < R.h) (hj : t < R.j) :
    R.price * R.h * ((R.d - t) / R.d) =
      R.τ * R.response t * (R.h - t) * R.factor t * R.N / (R.Y * R.O) := by
  have hh := sub_pos.mpr ht
  have hl := sub_pos.mpr (hj.trans H.jl)
  have hk := sub_pos.mpr hj
  have h₁ := H.dp
  have h₂ := H.hp
  have h₃ := H.Yp
  have h₄ := H.lp
  have h₅ := H.Op
  have h₆ := H.jpos
  have h₇ := H.Np
  simp only [Frame.price, Frame.W, sub_zero, Frame.response, Frame.factor]
  field_simp

theorem value_v :
    R.price * R.h * R.cover * ((R.d - R.v) / R.d) =
      R.τ * (R.h - R.v) * R.u * ((R.v - R.i) / (R.v - R.A)) * ((R.Y - R.v) / R.Y)*
        ((R.O - R.v) * R.N / ((R.N - R.v) * R.O)) * (R.factor R.v * R.cover) := by
  rw [mul_right_comm _ R.cover, H.value H.vh H.vj, H.atV]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem value_x :
    R.v * (R.price * R.h * R.cover) * ((R.x - R.d) / R.d) =
      R.weight * (R.n * (R.h - R.x) / (R.n - R.x)) * R.w * ((R.Y - R.x) / (R.Y * (1 - R.x)))*
        ((R.O - R.x) / R.O) * (R.factor R.x * R.cover) := by
  rw [mul_assoc R.v, ← neg_sub R.d R.x, neg_div, mul_neg, mul_right_comm _ R.cover,
    H.value H.xh H.xj]
  rw [← neg_mul, ← neg_div, ← neg_mul, ← neg_mul, ← neg_mul, ← neg_mul,
    neg_mul, ← mul_neg]
  rw [H.atX]
  have tau : R.τ * (R.θ * (R.x - R.ξ) / R.x) * R.N = R.n / R.i * (1 - R.ξ / R.x) := by
    have ht := H.θp
    have hn := H.Np
    have hi := H.ip
    have hx := H.xp
    unfold Frame.τ
    field_simp
  unfold Frame.weight
  simp only [div_eq_mul_inv, mul_inv_rev] at tau ⊢
  linear_combination R.v * (R.x - R.i) * (R.Y - R.x) * (1 - R.x)⁻¹*
    (R.O - R.x) * (R.n - R.x)⁻¹ * (R.h - R.x) * R.factor R.x * R.Y⁻¹ * R.O⁻¹ * R.cover * R.w * tau

end Valid

end
end SPR.N8.Estimate12
