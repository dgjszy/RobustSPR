import SPR.N9.Spur.Move

/-!
# One square for the sharper displacement needed with a quartic
-/

namespace SPR.N9.Spaced

noncomputable section


theorem cubic {v s : ℝ} (hv : 0 < v) (hs : 2 * s < v) :
    v ^ 2 * (v - 2 * s) < (2 * v - 3 * s) * (v - s) ^ 2 := by
  linarith only [mul_nonneg hv.le (sq_nonneg (5 * v - 13 * s)),pow_pos hv 3,
    mul_nonneg (sq_nonneg s) (sub_pos.mpr hs).le]

theorem strengthen {v u β τ a s d O : ℝ} (hu : 0 < u) (hv : u < v)
    (ha : 0 < a) (hs : 0 < s) (hs' : 2 * s < v) (hy : (v + a) * (v - s) ≤ v * u)
    (hl : v - u ≤ s) (hp : 0 < d) (ht : τ < β) (hb : v - β < s) (ho : β < v)
    (he : 2 * s * (v - s) * d ≤ a * v * (O - d))
    (hg : u * O * (β - τ) < (v - 2 * s) * (v - τ) * d) :
    2 * v * β + a * (v - β) < 2 * (v + a) * τ := by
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
  have h₁' : 2 * (v - s) * u * (β - τ) < a * v * (v - 2 * s) := by
    apply lt_of_mul_lt_mul_left _ hs.le
    linarith only [hr,mul_lt_mul_of_pos_left hb (mul_pos hw h₁)]
  have h₂' : 2 * (v + a) * (β - τ) < a * (2 * v - 3 * s) := by
    apply lt_of_mul_lt_mul_left _ (sq_pos_of_pos hv').le
    linarith only [mul_lt_mul_of_pos_left h₁' (hu.trans hv),
      mul_le_mul_of_nonneg_right hy (mul_pos hv' h₂).le,
      mul_lt_mul_of_pos_left (cubic (hu.trans hv) hs') ha]
  linarith only [h₂',mul_lt_mul_of_pos_left hb ha]

end
end SPR.N9.Spaced

