import Mathlib.Tactic

/-!
# The strict factor two without a preliminary factor three
-/

namespace SPR.N8.Corridor566

noncomputable section

/-- Above two, the linear term dominates the reciprocal loss. -/
theorem two {B U T Y : ℝ} (hu : 1 < U) (ht : U < T) (h : U * T * B < Y)
    (hy : Y < 3 * U + 2 * T - 3 - 1 / B) : B < 2 := by
  by_contra! hb
  have hp : 0 < B := by linarith only [hb]
  have he : 1 < U * T := one_lt_mul_of_lt_of_le hu (hu.trans ht).le
  have hc : 0 < U * T * B - 1 / 2 := by
    linarith only [hb, lt_mul_of_one_lt_left hp he]
  have hl : 2 * (U * T) + 1 / 2 ≤ U * T * B + 1 / B := by
    apply le_of_mul_le_mul_right _ hp
    rw [add_mul, add_mul, div_mul_cancel₀ _ hp.ne']
    linarith only [mul_nonneg (sub_nonneg.mpr hb) hc.le]
  linarith only [h, hy, hl, sq_nonneg (U - 5 / 4), mul_pos (sub_pos.mpr ht) (sub_pos.mpr hu)]

end
end SPR.N8.Corridor566
