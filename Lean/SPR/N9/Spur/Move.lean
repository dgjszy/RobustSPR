import SPR.N9.Spur.Distance

/-!
# One unscaled estimate for the two early roots
-/

namespace SPR.N9.Spur

noncomputable section


namespace Distance

/-- The contribution of the gain is retained before replacing v−2s by a square. -/
theorem move {v u β τ a s d O : ℝ} (hu : 0 < u) (hv : u < v)
    (ha : 0 < a) (hs : 0 < s) (hs' : 2 * s < v) (hy : v + a < 2 * u)
    (hl : v - u ≤ s) (hp : 0 < d) (ht : τ < β) (hb : v - β < s) (ho : β < v)
    (he : 2 * s * (v - s) * d ≤ a * v * (O - d))
    (hg : u * O * (β - τ) < (v - 2 * s) * (v - τ) * d) :
    v * β < (v + a) * τ := by
  have h₁ := sub_pos.mpr hs'
  have h₂ := sub_pos.mpr ht
  have h₃ := sub_pos.mpr ho
  have hw := mul_pos ha (hu.trans hv)
  have hr : 2 * s * (v - s) * u * (β - τ) < a * v * (v - 2 * s) * (v - β) := by
    have h₄ : u * (O - d) * (β - τ) < (v - 2 * s) * (v - β) * d := by
      have h : v - 2 * s ≤ u := by linarith only [hl,hs]
      linarith only [hg,mul_le_mul_of_nonneg_right h (mul_pos hp h₂).le]
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [mul_le_mul_of_nonneg_right he (mul_pos hu h₂).le,
      mul_lt_mul_of_pos_left h₄ hw]
  have hv' : 0 < v - s := by linarith
  have hf : 2 * u * (β - τ) < a * (v - s) := by
    apply lt_of_mul_lt_mul_left _ (mul_pos hs hv').le
    linarith only [hr,mul_lt_mul_of_pos_left hb (mul_pos hw h₁),
      mul_nonneg (mul_pos hs ha).le (sq_nonneg s)]
  linarith only [hf,mul_lt_mul_of_pos_right hy h₂,mul_lt_mul_of_pos_left hb ha]

end Distance

end
end SPR.N9.Spur

