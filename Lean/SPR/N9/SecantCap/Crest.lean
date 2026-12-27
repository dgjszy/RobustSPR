import SPR.N9.PeakReserve.Square

/-!
# A second application of the pole square to the free secant

The increasing distance to the fifth contact and the decreasing
residue allowance cannot be maximized independently.
-/

noncomputable section
namespace SPR.N9.SecantCap
open PeakReserve

variable {x u b D : ℝ}

/-- Largest possible saving when the contact is at distance x from s. -/
theorem crest (hx : 0 < x) (hu : x < u) (hb : 0 < b) (hbu : b ≤ u)
    (hd : 0 ≤ D) :
    x * max 0 (1 - D / (b * (u - x))) ≤ cost (u ^ 2) D / u := by
  have hp := hx.trans hu
  have h := sub_pos.mpr hu
  have hm := mul_pos hb h
  rw [mul_max_of_nonneg _ _ hx.le,mul_zero]
  refine max_le (div_nonneg (nonneg _ _) hp.le) ?_
  have ht := div_le_div_of_nonneg_left hd hm (mul_le_mul_of_nonneg_right hbu h.le)
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left ht 1) hx.le)
  rw [le_div_iff₀ hp]
  have ha := square (div_pos hx hp).le ((div_lt_one hp).mpr hu) (sq_nonneg u) hd
  apply le_trans _ ha
  have he : 1 - x / u = (u - x) / u := by field_simp
  rw [he]
  field_simp
  exact le_of_eq (by ring)

end SPR.N9.SecantCap
end
