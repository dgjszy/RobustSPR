import SPR.N8.Slope.Scalar

/-!
# A quartic chord paid for by the true second pole
-/

namespace SPR.N9.Initial

noncomputable section


theorem endpoint {y p₀ p₁ p₂ p₃ p₄ : ℝ} (hy : 0 ≤ y)
    (h₁ : 0 ≤ p₁) (h₂ : 0 ≤ p₂) (h₃ : 0 ≤ p₃)
    (he : p₀ + p₁ + p₂ + p₃ + p₄ = 1) :
    4 * (p₀ + p₁ * y + p₂ * y ^ 2 + p₃ * y ^ 3 + p₄ * y ^ 4) ≤
      4 - (p₁ + 2 * p₂ + 3 * p₃ + 4 * p₄) * (1 - y ^ 4) := by
  have hh := sq_nonneg (1 - y)
  linarith only [he,mul_nonneg h₁ (mul_nonneg hh
    (show 0 ≤ y ^ 2 + 2 * y + 3 by positivity)),
    mul_nonneg h₂ (sq_nonneg (1 - y ^ 2)),mul_nonneg h₃ (mul_nonneg hh
      (show 0 ≤ 3 * y ^ 2 + 2 * y + 1 by positivity))]

theorem threshold {y T D : ℝ} (hy : 1 ≤ 3 * y) (hy' : y < 1) (he : T * (1 - y) = 1)
    (hd : 51 ≤ 20 * D) : 4 ≤ (T + D) * (1 - y ^ 4) := by
  have hp : 0 ≤ y := by linarith
  have h₁ := mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ 17 * y ^ 2 + 16 * y + 9 by positivity)
  have h₂ := mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ 1 - y ^ 4 by
    simpa using sub_nonneg.mpr (pow_le_pow_left₀ hp hy'.le 4))
  have ht := congrArg (fun x => x * (1 + y + y ^ 2 + y ^ 3)) he
  linarith only [mul_nonneg h₁ (sub_pos.mpr hy').le,h₂,ht]

theorem pay {y T D p w : ℝ} (hy : 1 ≤ 3 * y) (hy' : y < 1) (he : T * (1 - y) = 1)
    (ht : 0 < T) (hd : 51 ≤ 20 * D) (hp : 0 ≤ p)
    (hw : 4 * w ≤ 4 - p * (1 - y ^ 4)) : (T + (D + p)) * w ≤ T + D := by
  have h₁ := threshold hy hy' he hd
  have h₂ : 0 ≤ 1 - y ^ 4 := by
    simpa using sub_nonneg.mpr (pow_le_pow_left₀ (by linarith : 0 ≤ y) hy'.le 4)
  linarith only [mul_le_mul_of_nonneg_left h₁ hp,
    mul_le_mul_of_nonneg_left hw (show 0 ≤ T + D + p by linarith),mul_nonneg (sq_nonneg p) h₂]

end
end SPR.N9.Initial

