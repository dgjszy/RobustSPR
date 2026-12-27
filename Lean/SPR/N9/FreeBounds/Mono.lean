import SPR.N9.FreeBounds.Rules

/-!
# Elementary scalar comparisons used before rounding
-/

noncomputable section
namespace SPR.N9.FreeBounds
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)

variable {x y X Y z Z a b t T : ℝ}

theorem upfrac (h : x ≤ y) (hx : 0 ≤ x) (ht : 0 < t) :
    x / (t + x) ≤ y / (t + y) := by
  rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg ht hx)
    (add_pos_of_pos_of_nonneg ht (hx.trans h))]
  linarith only [mul_le_mul_of_nonneg_left h ht.le]

theorem fixed_frac (h : x ≤ y) (hx : 0 < x) (ht : 0 ≤ t) :
    x / (x + t) ≤ y / (y + t) := by
  rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg hx ht)
    (add_pos_of_pos_of_nonneg (hx.trans_le h) ht)]
  linarith only [mul_le_mul_of_nonneg_left h ht]

theorem diag (ha : 0 < a) (hab : a ≤ b) (ht : 0 ≤ t) (hx : 0 ≤ x) :
    (t + b + x) / (b ^ 2 + b * x + x ^ 2) ≤ (t + a + x) / (a ^ 2 + a * x + x ^ 2) := by
  have hb := ha.trans_le hab
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr hab)
    (show 0 ≤ t * (a + b + x) + x * (a + b) + a * b by positivity)]

theorem diag_second (ha : 0 < a) (hx : 0 ≤ x) (hy : x ≤ y) (ht : 0 ≤ t) :
    (t + a + y) / (a ^ 2 + a * y + y ^ 2) ≤ (t + a + x) / (a ^ 2 + a * x + x ^ 2) := by
  have := hx.trans hy
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr hy)
    (show 0 ≤ t * (x + y + a) + a * (x + y) + x * y by positivity)]

theorem coeff_anti (ha : 0 < a) (hab : a ≤ b) (hx : 0 ≤ x)
    (hy : x ≤ y) (ht : 0 ≤ t) (hT : t ≤ T) :
    (t + b + y) / (b ^ 2 + b * y + y ^ 2) ≤ (T + a + x) / (a ^ 2 + a * x + x ^ 2) := by
  have h := (diag_second (ha.trans_le hab) hx hy ht).trans (diag ha hab ht hx)
  exact h.trans (div_le_div_of_nonneg_right
    (add_le_add_left (add_le_add_left hT _) _) (by positivity))


end SPR.N9.FreeBounds
end
