import SPR.N9.Anchor.Upper

/-!
# Eliminate the upper price with one logarithmic derivative
-/

namespace SPR.N9.Anchor

noncomputable section

private theorem adjust {y α s x G : ℝ} (ha : 0 < α) (ha' : α ≤ 1)
    (hx : 0 ≤ x) (hg : 0 ≤ G) (hy : y ≤ 4 - 3 * α)
    (he : 1 / s ≤ 2 + x + y + G) :
    α * (1 / s) ≤ 3 + x + G := by
  linear_combination α * he + α * hy + (x + G) * ha' + 3 * sq_nonneg (1 - α)

/-- A single comparison of value and slope at the third contact pays for all four
squares. Only the normalized width and its increment are used. -/
theorem cap {u v p q s h l x α y : ℝ}
    (hu : 0 < u) (hu' : u ≤ 1) (hv : u ≤ v) (hh : v ≤ h) (hl : v ≤ l)
    (hp : 0 < p) (hp' : p ≤ 1) (hq : 0 < q) (hq' : q ≤ 1)
    (hx : 0 < x) (ha : 0 < α) (ha' : α ≤ 1) (hy : y ≤ 4 - 3 * α)
    (he : 1 / s ≤ 2 + x + y + 2 * (1 / u - 1) + (1 / v - 1 / h) + (1 / v - 1 / l) +
      2 * (1 / p - 1) + 2 * (1 / q - 1)) :
    α * (1 / s) * (u * v * p * q) ^ 2 ≤ (3 + x * u) * (h * l) := by
  have hu₁ : 1 ≤ 1 / u := by simpa using one_div_le_one_div_of_le hu hu'
  have hp₁ : 1 ≤ 1 / p := by simpa using one_div_le_one_div_of_le hp hp'
  have hq₁ : 1 ≤ 1 / q := by simpa using one_div_le_one_div_of_le hq hq'
  have hvp := hu.trans_le hv
  have hh₁ := one_div_le_one_div_of_le hvp hh
  have hl₁ := one_div_le_one_div_of_le hvp hl
  let K := 3 + x + 2 * (1 / u - 1)
  have hk : 1 / u ≤ K := by unfold K; linarith only [hu₁,hx]
  have he' := envelope hu hv hh hl hu' hp hp' hq hq' hk
  have hadj := adjust (s := s) (G := 2 * (1 / u - 1) + (1 / v - 1 / h) + (1 / v - 1 / l)+
    2 * (1 / p - 1) + 2 * (1 / q - 1)) ha ha' hx.le
    (by linarith only [hu₁,hp₁,hq₁,hh₁,hl₁]) hy (by linarith only [he])
  have hb : α * (1 / s) * (v * p * q) ^ 2 ≤ K * (h * l) := by
    refine le_trans (mul_le_mul_of_nonneg_right hadj (sq_nonneg _)) ?_
    convert he' using 1
    unfold K
    ring
  have hf : K * u ^ 2 ≤ 3 + x * u := by
    unfold K
    rw [show (3 + x + 2 * (1 / u - 1)) * u ^ 2 = (1 + x) * (u * u) + 2 * u
      by field_simp; ring]
    nlinarith only [hu',mul_le_of_le_one_right hu.le hu',
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hu.le hu') hx.le]
  have hn := mul_nonneg (hvp.le.trans hh) (hvp.le.trans hl)
  have hw := mul_le_mul_of_nonneg_right hb (sq_nonneg u)
  rw [mul_right_comm K] at hw
  convert hw.trans (mul_le_mul_of_nonneg_right hf hn) using 1
  ring

end
end SPR.N9.Anchor

