import SPR.N8.Slope.Minor

/-!
# Multiplication by the two positive denominators
-/

namespace SPR.N8.Slope

open Polynomial

noncomputable section

variable {T A C E D L X Y : ℝ}

/-- Moving a deficit E to the denominator. -/
theorem move_deficit (ht : 0 < T) (hc : 0 < C) (he : 0 < T + E)
    (ha : 0 ≤ (A - T) * E) (hb : 2 * A - C = T - E)
    (hl : (T + E) * L ≤ T * X ^ 2) (hy : X ^ 2 ≤ Y) :
    T * C * L ≤ A ^ 2 * Y := by
  have hh := minor_factor (by rw [mul_comm]; exact hb) ht ha he
  apply le_of_mul_le_mul_left _ he
  calc
    _ = T*C*((T+E)*L) := by ring
    _ ≤ T*C*(T*X^2) := mul_le_mul_of_nonneg_left hl (mul_pos ht hc).le
    _ = T^2*C*X^2 := by ring
    _ ≤ A^2*(T+E)*Y := mul_le_mul hh hy (sq_nonneg _) (by positivity)
    _ = _ := by ring

/-- Replacing a square by the corresponding split product. -/
theorem move_excess (hc : 0 < C) (hb : 2 * A - C = D) (hl : T * L ≤ D * Y) (hy : 0 ≤ Y) :
    T * C * L ≤ A ^ 2 * Y := by
  subst D
  linarith only [mul_le_mul_of_nonneg_left hl hc.le,mul_nonneg (sq_nonneg (A-C)) hy]

end
end SPR.N8.Slope
