import SPR.N8.TailPeak.Frame

/-!
# Low logarithmic rates cannot pay the normalized curvature
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five

namespace Point


/-- The coefficient of the last root in the curvature budget is paid
by the strict chord, including when the numerator has a constant term. -/
theorem low_ratio {a e G L : ℝ} (ha : 1 < a) (hb : a ≤ 3 / 2)
    (he : 0 < e) (hp : a + e < G) (hg : 2 ≤ G) (hh : G ≤ 5 / 2) (hl : 0 < L)
    (hc : (G - a - e) * L < G * (a + e - 1)) :
    let V := 12 - 2 * e * (a + 3) + 2 * L * (3 - e)
    0 < V ∧ (G - 2) * V ≤ 2 * (G + (3 - e) + L) := by
  dsimp only
  have h₁ : 0 < 12 - 2 * e * (a + 3) := by
    linarith only [mul_pos (show 0 < 5 / 2 - a - e by linarith) (show 0 < a + 3 by linarith),
      mul_pos (sub_pos.mpr ha) (show 0 < 2 * a + 3 by linarith)]
  have h₂ : (G - 2) * (12 - 2 * e * (a + 3)) ≤ 6 - 4 * e := by
    linarith only [mul_le_mul_of_nonneg_right hh h₁.le,mul_pos he (sub_pos.mpr ha)]
  have h₃ : (G - 2) * (3 - e) ≤ 1 + (G - 2) * (G - a - e) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 4 - G by linarith),
      mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr hb)]
  have h₄ : 2 * (G - 2) * (G - a - e) * L ≤ G * (a + e - 1) := by
    have hr := mul_le_mul_of_nonneg_left hc.le (show 0 ≤ 2 * (G - 2) by linarith)
    have ht : 0 < G * (a + e - 1) := mul_pos (by linarith) (by linarith)
    linarith only [hr,mul_le_mul_of_nonneg_right hh ht.le]
  refine ⟨add_pos h₁ (mul_pos (by positivity) (by linarith)),?_⟩
  linarith only [h₂,h₄,mul_le_mul_of_nonneg_left h₃ hl.le,he,
    mul_pos (show 0 < G by linarith) (show 0 < 3 - a - e by linarith)]

end Point

end
end SPR.N8.TailPeak
