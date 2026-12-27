import SPR.N9.ArcRise.Ratio

/-!
# An exact cubic-product obstruction eliminating both last contacts

The two AM-GM remainders are evaluated on the same triple
x, y, Z H G / (x y). No cube root is needed in the statement.
-/
namespace SPR.N9.ArcRise
noncomputable section
variable {Z J H G x y a u : ℝ}

/-- The first and second elementary symmetric functions share a geometric mean. -/
theorem pair (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hu : a ^ 3 ≤ u) :
    0 ≤ (x + y - 3 * a) * (x * y) + u ∧
    0 ≤ (x * y) ^ 2 - 3 * a ^ 2 * (x * y) + u * (x + y) := by
  let b := Real.sqrt (x * y)
  have hp := mul_pos hx hy
  have hb : 0 < b := Real.sqrt_pos.mpr hp
  have he : b ^ 2 = x * y := Real.sq_sqrt hp.le
  have hs : 2 * b ≤ x + y := by
    by_contra! h
    have hn := mul_self_lt_mul_self (add_pos hx hy).le h
    linarith only [hn, he, sq_nonneg (x - y)]
  rw [← he]
  constructor
  · have ht := mul_nonneg (sq_nonneg (b - a)) (by positivity : 0 ≤ 2 * b + a)
    linarith only [ht, hu, mul_le_mul_of_nonneg_right hs (sq_nonneg b)]
  · have ht := mul_nonneg (sq_nonneg (b - a)) (by positivity : 0 ≤ b * (b + 2 * a))
    linarith only [ht, mul_le_mul_of_nonneg_right hs (pow_nonneg ha.le 3),
      mul_le_mul_of_nonneg_right hu (add_pos hx hy).le]

/-- The last two distances disappear from the product test. -/
theorem cubic (hj : 0 < J) (hx : 0 < x) (hy : 0 < y)
    (he : 0 < bill Z J H G x y) (ha : 0 < a) (hu : a ^ 3 ≤ Z * (H * G)) :
    (J + a) ^ 3 < (J + Z) * (J - H) * (J - G) := by
  obtain ⟨h₁, h₂⟩ := pair hx hy ha hu
  have hp := mul_pos hx hy
  apply lt_of_mul_lt_mul_right _ hp.le
  unfold bill at he
  linarith only [mul_pos hj he, mul_nonneg (sq_nonneg J) h₁, mul_nonneg hj.le h₂,
    mul_le_mul_of_nonneg_right hu hp.le]

end
end SPR.N9.ArcRise
