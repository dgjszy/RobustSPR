import SPR.N9.Plane.Rho

/-!
# A three-term positive remainder replaces four endpoint comparisons
-/
namespace SPR.N9.Plane
noncomputable section

namespace Data
variable (P : Data)

/-- Clearing the two fees after lowering I to Q + l. -/
theorem balance {A Q l x y : ℝ} (ha : 0 < A) (haq : A < Q) (hl : 0 ≤ l)
    (hy : 0 < y) (hx : y < x) :
    y * (Q + l + x) * A * (A + x) * (Q + y) <
      Q * x * (A + y + l) * (A * (Q + y) + y * (A + x)) := by
  have hq := ha.trans haq
  have hp := hy.trans hx
  have hd := sub_pos.mpr haq
  have he := sub_pos.mpr hx
  rw [← sub_pos]
  calc
    0 < (Q - A) * x * y ^ 2 * (A + x) + (x - y) * A ^ 2 * Q * (Q + y) +
      l * ((Q - A) * x + A * (x - y)) * (A * Q + A * y + x * y) := by positivity
    _ = _ := by ring

/-- The actual second position y pays both terms of the central budget. -/
theorem shared {A Q l x y I : ℝ} (ha : 0 < A) (haq : A < Q) (hl : 0 ≤ l)
    (hy : 0 < y) (hx : y < x) (hi : Q + l ≤ I) :
    y / (A + y + l) < x / (I + x) * I * (Q / (Q + l)) *
      (1 / (A + x) + y / (A * (Q + y))) := by
  have hq := ha.trans haq
  have hp := hy.trans hx
  have hj := add_pos_of_pos_of_nonneg hq hl
  have hh := hj.trans_le hi
  have he : (Q + l) / (Q + l + x) ≤ I / (I + x) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hi hp.le]
  rw [div_mul_eq_mul_div, mul_div_assoc]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hp.le) (by positivity))
    (by positivity))
  field_simp
  linarith only [balance ha haq hl hy hx]
end Data

end
end SPR.N9.Plane
