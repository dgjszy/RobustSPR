import Mathlib.Tactic

/-!
# Splitting the joint budget of the two early rows

An elementary majorant suffices in place of the smaller root of the
intersection quadratic. It is essential to use the same first weak
root in both inequalities. All quantities are homogeneous in z.
-/

noncomputable section
namespace SPR.N9.PeakBand

variable {W U r R z P c s e Y τ : ℝ}

/-- The complementary budgets first give a half bound. Feeding it back
into the affine comparison saves a positive multiple of R. -/
theorem allocate (hR : 0 < R) (hz : 2 * R < z) (ht₀ : 0 < τ) (ht : τ < 1)
    (hy : 1 ≤ Y) (ha : W < Y * τ)
    (hb : W * (z - R * τ) < (z - R) * Y * (1 - τ)) :
    W * (4 * z - 3 * R) < 2 * (z - R) * Y := by
  have h₀ : 0 < z - R := by linarith
  have hp : 0 < Y := zero_lt_one.trans_le hy
  have h₁ : W < Y * (1 - τ) := by
    apply lt_of_mul_lt_mul_right _ h₀.le
    rcases le_or_gt W 0 with hw | hw
    · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hw h₀.le)
        (mul_pos (mul_pos hp (sub_pos.mpr ht)) h₀)
    linarith only [hb,mul_pos (mul_pos hw hR) (sub_pos.mpr ht)]
  have h₂ : 0 < Y - 2 * W := by linarith only [ha,h₁]
  have hv : 0 < 2 * z - 3 * R := by linarith
  linarith only [hb,mul_pos h₂ (mul_pos hR ht₀),mul_lt_mul_of_pos_right ha hv]

/-- Both positive remainders survive the limiting case 2R = z. -/
theorem split_cost (hR : 0 < R) (hz : 2 * R < z) (he : R < e) (he' : e < z)
    (hy : 1 ≤ Y) (ha : W * (4 * z - 3 * R) < 2 * (z - R) * Y) :
    17 * (e + (z - e) * W) < 12 * (z + e - R) * Y := by
  have hd : 0 < 4 * z - 3 * R := by linarith
  have hv : 0 < 14 * z - 19 * R := by linarith
  have hp : 0 < (12 * (z - R) - 5 * e) * (4 * z - 3 * R) - 34 * (z - e) * (z - R) := by
    linarith only [sq_pos_of_pos hR, mul_pos hR (sub_pos.mpr hz),
      sq_nonneg (z - 2 * R),mul_pos (sub_pos.mpr he) hv]
  apply lt_of_mul_lt_mul_right _ hd.le
  linarith only [mul_pos hp (zero_lt_one.trans_le hy),
    mul_lt_mul_of_pos_left ha (sub_pos.mpr he'),
    mul_le_mul_of_nonneg_right hy (mul_pos (hR.trans he) hd).le]

end SPR.N9.PeakBand
end
