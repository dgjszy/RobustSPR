import SPR.N9.HighBill.Capacity

/-!
# A complete scalar criterion with one denominator on a closed ray
-/
namespace SPR.N9.HighBill
noncomputable section

/-- Multiply out (A + y)(H + I y) + L. If the stationary point lies
outside the positive ray, the first condition suffices. -/
def Safe (A H I L : ℝ) : Prop :=
  0 ≤ A * H + L ∧ (0 ≤ A * I + H ∨ (A * I - H)^2 ≤ 4 * I * L)

namespace Safe
variable {A H I L : ℝ}

theorem sound (h : Safe A H I L) (hi : 0 ≤ I) (ha : 0 < A)
    (hl : 0 ≤ L) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ H + I * y + L / (A + y) := by
  have hp : 0 < A + y := by positivity
  apply nonneg_of_mul_nonneg_left _ hp
  rw [add_mul,div_mul_cancel₀ _ hp.ne']
  rcases h with ⟨h₀,h₁ | h₁⟩
  · linarith only [h₀,mul_nonneg h₁ hy,mul_nonneg hi (sq_nonneg y)]
  rcases eq_or_lt_of_le hi with rfl | ht
  · simp only [mul_zero,zero_mul,zero_sub,neg_sq] at h₁
    have hz : H = 0 := by nlinarith
    simp [hz,hl]
  apply nonneg_of_mul_nonneg_right _ ht
  linarith only [h₁,sq_nonneg (2 * I * y + A * I + H)]

theorem complete (ha : 0 < A)
    (h : ∀ y, 0 ≤ y → 0 ≤ H + I * y + L / (A + y)) (hi : 0 < I) :
    Safe A H I L := by
  have aux (y : ℝ) (hy : 0 ≤ y) : 0 ≤ (A + y) * (H + I * y) + L := by
    have hp : 0 < A + y := by positivity
    simpa only [mul_add (A + y) (H + _),mul_div_cancel₀ _ hp.ne']
      using mul_nonneg hp.le (h y hy)
  refine ⟨by simpa using aux 0 le_rfl,?_⟩
  rcases le_total 0 (A * I + H) with hs | hs
  · exact Or.inl hs
  right
  have hx := aux (-(A * I + H) / (2 * I))
    (div_nonneg (neg_nonneg.mpr hs) (by positivity))
  field_simp at hx
  linarith only [hx]

end Safe

end
end SPR.N9.HighBill
