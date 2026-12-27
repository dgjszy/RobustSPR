import SPR.N9.GapCost.Eliminate

/-!
# A shifted difference-of-square-roots bound

The cost U need not be positive. Positivity follows from the earlier
contact whenever the comparison is informative.
-/
namespace SPR.N9.RetainPole
noncomputable section
open GapCost
variable {s u d U A : ℝ}

/-- Scaling all three locations avoids any assumption on the sign of U. -/
theorem scale_cap (hs : s < u) (hd : u < d) (ha : 0 ≤ A) :
    (u - s) * (U - A / (d - u)) ≤ rebate (U * (d - s)) A := by
  by_cases h : 0 < U
  · have he := cap (mul_lt_mul_of_pos_left hs h) (mul_lt_mul_of_pos_left hd h) ha
    rw [← mul_sub, ← mul_sub, ← mul_sub] at he
    refine le_trans (le_of_eq ?_) he
    have hp := sub_pos.mpr hd
    field_simp
  · have he := sub_nonpos.mpr ((le_of_not_gt h).trans (div_nonneg ha (sub_pos.mpr hd).le))
    exact (mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hs).le he).trans (sq_nonneg _)

/-- We can reduce the third true root to the sixth observed point. -/
theorem slope_bound {F h v Y x ρ : ℝ}
    (hs : s < u) (hu : u < v) (hd : v < d) (hx : d < x) (hh : x < h) (hy : x < Y)
    (hp : 0 ≤ ρ) (hf : 0 ≤ F)
    (he : (v - u) * F * GapRatio.tail h Y d v <
      (u - s) * (GapRatio.tail h Y d u - GapRatio.tail h Y d v -
        (v - u) * ρ * GapRatio.tail h Y d v)) :
    F * ((h - v) * (x - v)) <
      rebate ((d - v - ρ * ((h - v) * (x - v))) * (d - s)) ((h - d) * (x - d)) := by
  have hv := sub_pos.mpr hd
  have hw := sub_pos.mpr hu
  have ht := sub_pos.mpr hs
  have hj := sub_pos.mpr (hu.trans hd)
  have hb := sub_pos.mpr (hx.trans hh)
  have hk := sub_pos.mpr (hd.trans (hx.trans hh))
  have hg := sub_pos.mpr hy
  have hi := mul_pos hk hg
  have hm := mul_pos hb hg
  rw [tail_difference hu hd] at he
  unfold GapRatio.tail at he
  have h₁ : F * ((h - v) * (Y - v)) <
      (u - s) * (d - v - ρ * ((h - v) * (Y - v)) - (h - d) * (Y - d) / (d - u)) := by
    field_simp at he ⊢
    linarith only [he]
  refine lt_of_lt_of_le ?_ (scale_cap hs (hu.trans hd) (mul_pos hb (sub_pos.mpr hx)).le)
  have h₂ := mul_nonneg hf hi.le
  have h₃ := mul_nonneg ht.le (mul_nonneg hp hi.le)
  have h₄ := mul_nonneg ht.le (div_nonneg hm.le hj.le)
  rw [show Y - x = (Y - d) - (x - d) by ring, mul_sub (h - d), sub_div] at h₄
  linarith only [h₁, h₂, h₃, h₄]

end
end SPR.N9.RetainPole
