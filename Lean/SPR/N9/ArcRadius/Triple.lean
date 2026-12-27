import SPR.N9.ArcRise.Cubic

/-!
# Constrained cubic product

When xy is at most b² and b³ is at most U, both symmetric sums of
x, y, U/(xy) are minimized by moving x and y to b. The proof at U=b³
is AM-GM. The two differences then only increase with U.
-/
namespace SPR.N9.ArcRadius
noncomputable section

variable {x y U b J H G Z : ℝ}

theorem bounded (hx : 0 < x) (hy : 0 < y) (hb : 0 < b)
    (hxy : x * y ≤ b ^ 2) (hu : b ^ 3 ≤ U) :
    (2 * b * b ^ 2 + U) * (x * y) ≤ ((x + y) * (x * y) + U) * b ^ 2 ∧
    (b ^ 2 * b ^ 2 + 2 * b * U) * (x * y) ≤
      ((x * y) ^ 2 + (x + y) * U) * b ^ 2 := by
  have he : 2 * (x * y) ≤ b * (x + y) := by
    apply le_of_sq_le_sq _ (mul_pos hb (add_pos hx hy)).le
    linarith only [mul_le_mul_of_nonneg_right hxy (mul_pos hx hy).le,
      mul_nonneg (sq_nonneg b) (sq_nonneg (x - y))]
  obtain ⟨h₁, h₂⟩ := ArcRise.pair hx hy hb (le_refl (b ^ 3))
  constructor
  · linarith only [mul_nonneg (sq_nonneg b) h₁,
      mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hxy)]
  · linarith only [mul_nonneg (sq_nonneg b) h₂,
      mul_nonneg (mul_nonneg hb.le (sub_nonneg.mpr hu)) (sub_nonneg.mpr he)]

/-- Test a proposed upper bound for the geometric mean of the last two distances. -/
theorem strict (hx : 0 < x) (hy : 0 < y) (hj : 0 < J)
    (he : 0 < ArcRise.bill Z J H G x y)
    (hb : 0 < b) (hxy : x * y ≤ b ^ 2) (hu : b ^ 3 ≤ Z * (H * G)) :
    (J + b) ^ 2 * (J * b ^ 2 + Z * (H * G)) <
      b ^ 2 * ((J + Z) * (J - H) * (J - G)) := by
  obtain ⟨h₁, h₂⟩ := bounded hx hy hb hxy hu
  apply lt_of_mul_lt_mul_right _ (mul_pos hx hy).le
  unfold ArcRise.bill at he
  linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg J),
    mul_le_mul_of_nonneg_left h₂ hj.le, mul_pos (mul_pos hj (sq_pos_of_pos hb)) he]

end
end SPR.N9.ArcRadius
