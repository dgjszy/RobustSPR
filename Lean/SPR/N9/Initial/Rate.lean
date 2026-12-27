import SPR.N9.Initial.Orthant

/-!
# Using the initial chord to lower-bound the cost of one degree
-/

namespace SPR.N9.Initial

noncomputable section


theorem slope_min {x n s c A : ℝ} (hx : 8 ≤ 5 * x) (hn : x ≤ n) (hc : 0 < c)
    (ha : A * (c + 1) ≤ 2 * c) (hs : s * (x + 1) ≤ 2 * x) :
    51 ≤ 20 * (2 * n + x + c - 2 * A - s) ∧ x < 2 * n + x + c - 2 * A - s := by
  have hg : 0 < x + 1 := by linarith
  have h₁ : -1 ≤ c - 2 * A := by
    apply le_of_mul_le_mul_right _ (add_pos hc zero_lt_one)
    linarith only [ha,sq_nonneg (c - 1)]
  have h₂ : 51 ≤ 20 * (3 * x - 1 - s) := by
    apply le_of_mul_le_mul_right _ hg
    linarith only [hs,mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 12 * x + 9 by linarith),hx]
  have h₃ : 0 < 2 * x - 1 - s := by
    apply lt_of_mul_lt_mul_right _ hg.le
    linarith only [hs,mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 2 * x + 2 by linarith),hx]
  exact ⟨by linarith only [h₁,h₂,hn],by linarith only [h₁,h₃,hn]⟩

end
end SPR.N9.Initial

