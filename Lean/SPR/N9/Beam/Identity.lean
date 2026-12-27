import Mathlib.Tactic

/-!
# Two rational identities for a moving secant
-/

namespace SPR.N9.Beam

noncomputable section


/-- Projective factors at the two region-3 contacts. -/
def val (O D H K X : ℝ) := (1 - O * X) * (1 - D * X) / ((1 - H * X) * (1 - K * X))
def pivot (O D C X h : ℝ) := (h - O) * (1 - C * h) * (D - h) / (h * (1 - X * h) * (1 - h))

theorem normal_val {O D H K U : ℝ} (hh : 0 < 1 - H * U) (hk : 0 < 1 - K * U) :
    (1 - H * U) * (1 - K * U) * val O D H K U = (1 - O * U) * (1 - D * U) :=
  mul_div_cancel₀ _ (mul_pos hh hk).ne'

theorem normal_pivot {O D C U h : ℝ} (hp : 0 < h) (h₁ : h < 1) (hu : 0 < 1 - U * h) :
    h * (1 - U * h) * (1 - h) * pivot O D C U h = (h - O) * (1 - C * h) * (D - h) :=
  mul_div_cancel₀ _ (mul_pos (mul_pos hp hu) (sub_pos.mpr h₁)).ne'

variable {O D H K U C F T J : ℝ}

set_option maxHeartbeats 1100000 in
-- Clear the two pole denominators at once, keeping the three readings as variables.
theorem secant_eq {y z : ℝ}
    (hf : (1 - H) * (1 - K) * F = (1 - O) * (1 - D))
    (ht : (1 - H * U) * (1 - K * U) * T = (1 - O * U) * (1 - D * U))
    (hy : H * (1 - U * H) * (1 - H) * y = (H - O) * (1 - C * H) * (D - H))
    (hz : K * (1 - U * K) * (1 - K) * z = (K - O) * (1 - C * K) * (D - K))
    (hj : (1 - U) * J = (1 - C) * F - (U - C) * T) :
    (1 - H) * (1 - K) * (1 - H * U) * (1 - K * U) * (1 - U) *
      (H * K * (z - y) - (K - H) * (O * D - H * K * J)) = 0 := by
  linear_combination H * (1 - H * U) * (1 - H) * (1 - U) * hz -
    K * (1 - K * U) * (1 - K) * (1 - U) * hy +
    (K - H) * H * K * ((1 - C) * (1 - H * U) * (1 - K * U) * hf - (U - C) * (1 - H) * (1 - K) * ht +
      (1 - H) * (1 - K) * (1 - H * U) * (1 - K * U) * hj)

theorem value_eq
    (hf : (1 - H) * (1 - K) * F = (1 - O) * (1 - D))
    (ht : (1 - H * U) * (1 - K * U) * T = (1 - O * U) * (1 - D * U))
    (hj : (1 - U) * J = (1 - C) * F - (U - C) * T) :
    (H - O) * (D - H) * (1 - U) = (1 - H) * (1 - H * U) *
      (H * (1 - K * C) * (T - F) - (1 - U) * (O * D - H * K * J)) := by
  linear_combination H * (1 - H * U) * hf - H * (1 - H) * ht - H * K * (1 - H) * (1 - H * U) * hj

end
end SPR.N9.Beam

