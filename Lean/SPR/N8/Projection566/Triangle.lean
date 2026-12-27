import SPR.N8.Projection566.Odd

/-!
# Linearizing the odd tail estimate on the full interval
-/

namespace SPR.N8.Projection566

noncomputable section

open Corridor566

namespace Profile

variable (P : Profile)

/-- Test any lower value of the amplitude. The tangent to the
three-halves power also works when its value has become negative. -/
theorem odd_z {y : ℝ} (hy : 0 ≤ y) (hs : y ≤ √(P.ε * P.X) * (1 - P.X)) :
    2 * y / (2 + 3 * y) ≤ P.Z := by
  have hz := P.Zp
  have hp := sub_pos.mpr P.Z1
  rw [div_le_iff₀ (by positivity)]
  by_cases h : 2 ≤ 3 * P.Z
  · linarith only [hz, mul_le_mul_of_nonneg_right h hy]
  have h₁ : y^2 * (1 - P.Z)^3 < P.Z^2 := by
    apply lt_of_le_of_lt _ P.outer
    apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hs 2)
      (pow_nonneg hp.le 3))
    rw [mul_pow, Real.sq_sqrt (mul_pos P.εp P.Xp).le]
    exact le_of_eq (by ring)
  have h₂ : (2 - 3 * P.Z)^2 ≤ 4 * (1 - P.Z)^3 := by
    linarith only [mul_nonneg (sq_nonneg P.Z)
      (show 0 ≤ 3 - 4 * P.Z by linarith only [h])]
  have h₃ : (y * (2 - 3 * P.Z))^2 < (2 * P.Z)^2 := by
    rw [mul_pow, mul_pow 2]
    linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (sq_nonneg y)]
  nlinarith only [hz, h₃]

end Profile

end
end SPR.N8.Projection566
