import SPR.N8.Bounds445.Ratios

/-!
# Minimum of a fourth-power ratio on an arbitrary closed interval
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic


/-- Project the stationary point to the interval. -/
def pivot (l u y : ℝ) := max l (min u ((4*y-1)/3))

theorem pivot_sign {x y l u : ℝ} (hl : l ≤ x) (hu : x ≤ u) :
    0 ≤ (pivot l u y-x) * (4*y-1-3*pivot l u y) := by
  unfold pivot
  rcases le_total ((4*y-1)/3) l with h|h
  · rw [max_eq_left ((min_le_right _ _).trans h)]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hl) (by linarith only [h])
  rw [max_eq_right (le_min (hl.trans hu) h)]
  rcases le_total u ((4*y-1)/3) with hv|hv
  · rw [min_eq_left hv]
    exact mul_nonneg (sub_nonneg.mpr hu) (by linarith only [hv])
  · rw [min_eq_right hv]
    exact le_of_eq (by ring)

theorem pivot_lt {x y l u : ℝ} (hl : l ≤ x) (hy : x < y) (hc : pivot l u y < 1) :
    pivot l u y < y := by
  rcases le_total 1 y with h|h
  · exact hc.trans_le h
  rcases h.eq_or_lt with he|he
  · exact hc.trans_eq he.symm
  exact max_lt (hl.trans_lt hy) (lt_of_le_of_lt (min_le_right _ _) (by linarith only [he]))

theorem tangent (x c : ℝ) :
    (1-c)^4 + 4*(1-c)^3*(c-x) ≤ (1-x)^4 := by
  linarith only [mul_nonneg (sq_nonneg (x-c))
    (add_nonneg (sq_nonneg ((1-x)+(1-c))) (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num)
      (sq_nonneg (1-c))))]

/-- The tangent inequality holds even if an endpoint is a stationary point. -/
theorem pivot_bound {x y l u : ℝ} (hl : l ≤ x) (hu : x ≤ u) (hy : x < y)
    (hc : pivot l u y < 1) :
    (1-pivot l u y)^4 * (y-x) ≤ (1-x)^4 * (y-pivot l u y) := by
  have hp := pivot_lt hl hy hc
  linarith only [mul_le_mul_of_nonneg_right (tangent x (pivot l u y))
    (sub_nonneg.mpr hp.le), mul_nonneg (pow_nonneg (sub_nonneg.mpr hc.le) 3)
      (pivot_sign (y := y) hl hu)]

end
end SPR.N8.Bounds445
