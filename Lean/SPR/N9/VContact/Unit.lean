import SPR.N9.VContact.Price
import SPR.N9.Summit.Panel

/-!
# Clearing the two physical scale factors on the fourth row
-/
namespace SPR.N9.Bend.Fan
noncomputable section
open Normal SplitGain Ratio Polynomial RatioCost
variable (L : Fan)

theorem unit_paid :
    (L.S₀ - L.V) * (L.V - L.H₀) * (L.V - L.B₀) * (L.E₀ - L.V) * L.H.eval L.a <
      (L.C₀ - L.V) * (L.V - L.D₀) * (L.V - L.tip) * (L.X₀ - L.V) * L.H₁.eval L.a := by
  have h₁ := mul_pos (mul_pos (sub_pos.mpr L.VS) (sub_pos.mpr (L.descending L.av L.vh)))
    (sub_pos.mpr (L.descending L.av L.vB))
  have h₂ := add_pos L.yv L.offset_pos
  have h₃ := mul_pos (sub_pos.mpr (L.VX.trans (L.XU.trans L.UE))) L.bill.pos
  have h := mul_lt_mul_of_pos_right (mul_lt_mul (add_lt_add_right L.beta_gt L.V)
    L.v_unit.le h₃ (add_pos L.yv (L.offset_pos.trans L.beta_gt)).le)
    (mul_pos (mul_pos h₁ L.yv) L.H₀p)
  apply lt_of_mul_lt_mul_right _ (mul_pos (mul_pos h₂ L.yv) L.bill.pos).le
  linarith only [h,L.read_v]

/-- Keep the true volume fraction, with no replacement of s by a secant. -/
theorem unit_charged {τ : ℝ} (hτ : τ ≤ L.tip) :
    (L.S₀ - L.V) * (1 - L.H₀) * (1 - L.B₀) * (L.E₀ - L.V) * L.H.eval L.a <
      (L.C₀ - L.V) * (1 - L.D₀) * (L.X₀ - L.V) * L.H₁.eval L.a * (1 - τ) := by
  have hp := mul_pos (sub_pos.mpr L.VS) (sub_pos.mpr (L.VX.trans (L.XU.trans L.UE)))
  have hf := mul_lt_mul_of_pos_right L.actual_factor (mul_pos hp L.H₀p)
  have h₁ : 0 < 1 - L.D₀ := sub_pos.mpr L.cut.D1
  have he := mul_lt_mul_of_pos_right L.unit_paid h₁
  have ht := mul_pos (mul_pos (sub_pos.mpr L.CV) (sub_pos.mpr L.DV)) (sub_pos.mpr L.VX)
  apply lt_of_mul_lt_mul_right _ (mul_pos L.yv (sub_pos.mpr L.DV)).le
  have h := (mul_le_mul_of_nonneg_left hτ L.yv.le).trans_lt
    (mul_lt_of_lt_one_left L.tip_pos L.V1)
  linarith only [hf,he,mul_lt_mul_of_pos_left h (mul_pos (mul_pos ht L.H₁p) h₁)]

end
end SPR.N9.Bend.Fan
