import SPR.N8.Central.Bias

/-!
# The two right poles across the last chord
-/

namespace SPR.N9.Pivot

noncomputable section


open SPR.N8.Central

def gap (M B N n i j : ℝ) := M/((N-i)*(N-j))-B/((n-i)*(n-j))

variable {M B N n i j x y Z d : ℝ}

theorem scale (hi : i < N) (hj : j < N) (hn : N < n) :
    gap M B N n i j * ((N-i)*(N-j)) = M - B * (weight N n i * weight N n j) := by
  have h₁ := sub_pos.mpr hi
  have h₂ := sub_pos.mpr hj
  have h₃ := sub_pos.mpr (hi.trans hn)
  have h₄ := sub_pos.mpr (hj.trans hn)
  unfold gap weight
  field_simp

theorem increase (hb : 0 ≤ B) (hi : i ≤ x) (hj : j ≤ y)
    (hx : x < N) (hy : y < N) (hn : N < n) (hp : 0 ≤ gap M B N n i j) :
    gap M B N n i j ≤ gap M B N n x y := by
  apply le_of_mul_le_mul_right _ (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy))
  refine le_trans (b := gap M B N n i j * ((N-i)*(N-j))) (mul_le_mul_of_nonneg_left ?_ hp) ?_
  · exact mul_le_mul (sub_le_sub_left hi _) (sub_le_sub_left hj _) (sub_pos.mpr hy).le
      (sub_pos.mpr (hi.trans_lt hx)).le
  rw [scale (hi.trans_lt hx) (hj.trans_lt hy) hn,scale hx hy hn]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (mul_le_mul (weight_le hi hx hn) (weight_le hj hy hn)
      (weight_pos hy hn).le (weight_pos (hi.trans_lt hx) hn).le) hb) _

/-- This is a secant through two poles, no intermediate derivative is used. -/
theorem across (hb : 0 ≤ B) (hd : d < x) (hx : x < y) (hy : y < N)
    (hn : N < n) (hz : n < Z) (ht : gap M B N n x y < 0) :
    0 < gap M B N n d Z := by
  have h₁ := weight_le hd.le (hx.trans hy) hn
  have h₂ : weight N n y ≤ 1 :=
    (div_le_one (sub_pos.mpr (hy.trans hn))).mpr (sub_le_sub_right hn.le _)
  have h₃ := mul_neg_of_neg_of_pos ht
    (mul_pos (sub_pos.mpr (hx.trans hy)) (sub_pos.mpr hy))
  rw [scale (hx.trans hy) hy hn] at h₃
  have h₄ := (sub_neg.mp h₃).trans_le (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (weight_pos (hx.trans hy) hn).le h₂ |>.trans h₁) hb)
  have h₅ := sub_pos.mpr (hd.trans (hx.trans hy))
  have h₆ := sub_pos.mpr (hd.trans (hx.trans (hy.trans hn)))
  have h₇ := sub_pos.mpr hz
  have h₈ := sub_pos.mpr (hn.trans hz)
  rw [gap,← neg_sub Z N,← neg_sub Z n,mul_neg,mul_neg,div_neg,div_neg,
    sub_pos,neg_lt_neg_iff,div_lt_div_iff₀ (mul_pos h₅ h₈) (mul_pos h₆ h₇)]
  rw [weight,← mul_div_assoc,lt_div_iff₀ h₆] at h₄
  linarith only [mul_lt_mul_of_pos_right h₄ h₇,mul_nonneg (mul_nonneg hb h₅.le)
    (sub_pos.mpr hn).le]

end
end SPR.N9.Pivot

