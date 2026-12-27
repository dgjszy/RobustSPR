import SPR.N9.Normal.Products

/-!
# The first three contacts give a strict three-unit lower bound
-/

namespace SPR.N9.Anchor

noncomputable section

/-- The gain at the first weak even root is controlled by the upper odd price.
The second contact retains one factor from the first double pair. -/
theorem lower {x A B H J m : ℝ} (hx : 0 < x) (hA : x < A) (hB : A < B)
    (hH : 0 < H) (hm : 0 < m) (hm' : m ≤ 1)
    (h₁ : x * J * (1 + A * m) ≤ H * (A - x))
    (h₂ : (1 - J) * (1 + B) * (1 + H) ≤ H) :
    x * (3 + x * m) < B * (1 + H) := by
  have ha := hx.trans hA
  have hb := ha.trans hB
  have h₃ : (1 - J) * (1 + A * m) * (1 + H) ≤ H := by
    by_cases h : 0 ≤ 1 - J
    · refine le_trans ?_ h₂
      gcongr
      exact (mul_le_of_le_one_right ha.le hm').trans hB.le
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (by positivity))
      (by positivity)) hH.le
  apply lt_of_mul_lt_mul_left _ hH.le
  linear_combination
    (1 + H) * h₁ + x * h₃ + (H * (1 + H)) * hB + (H * x * m) * hA +
    x * sq_nonneg (H - 1) + mul_pos (mul_pos hx ha) hm

end
end SPR.N9.Anchor

