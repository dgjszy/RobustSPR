import SPR.N9.Triangle.Band

/-!
# One joint obstruction from the low and high prices

The outer distance bounds both a product with the early price and a
product with the fourth gap. Neither estimate divides by the first row.
-/

noncomputable section
namespace SPR.N9.Triangle

variable {A B Q y m c R P r s g U H : ℝ}

theorem strict_bill (ha : 0 < A) (hy : 0 ≤ y) (hr : 0 < r) (hs : r < s) (hz : s < 1)
    (hc : c ≤ P) (hp : P < 1) (hl : m * c * R < r * s)
    (he : m * c + A * (B + r + (1 - c) * Q) < s)
    (ht : y * (1 - c) ≤ (1 - r) * (1 - s)) : bill A B Q y m c R P < 1 := by
  have hu : y * (1 - P) ≤ 1 - s := by
    linarith only [ht,mul_nonneg hy (sub_nonneg.mpr hc),mul_pos hr (sub_pos.mpr hz)]
  have hv : s ≤ 1 - y * (1 - P) := by linarith only [hu]
  have hw := (hr.trans hs).trans_le hv
  have hq : m * c * R * (A + y * (1 - P)) / (1 - y * (1 - P)) <
      r * (A + y * (1 - P)) := by
    rw [div_lt_iff₀ hw]
    have h₁ := hl.trans_le (mul_le_mul_of_nonneg_left hv hr.le)
    have h₂ := add_pos_of_pos_of_nonneg ha (mul_nonneg hy (sub_pos.mpr hp).le)
    linarith only [mul_lt_mul_of_pos_right h₁ h₂]
  unfold bill
  linarith only [he,hq,ht,mul_le_mul_of_nonneg_left hu hr.le]

theorem join (ha : 0 < A) (hh : A ≤ H) (hb : 0 ≤ B) (hr : 0 < r) (hc : c < 1)
    (hf : A * Q ≤ H * g) (hu : B + r + (1 - c) * g < U)
    (he : m * c + H * U < s) : m * c + A * (B + r + (1 - c) * Q) < s := by
  linarith only [he,mul_lt_mul_of_pos_left hu (ha.trans_le hh),
    mul_le_mul_of_nonneg_right hh (add_nonneg hb hr.le),
    mul_le_mul_of_nonneg_left hf (sub_pos.mpr hc).le]

/-- The four scalar payments have no common point. -/
theorem obstruction {w : Bool} (hR : 0 < R) (hP : R < P) (h₁ : P + R < 1)
    (hw : region w R P) (hb : 0 ≤ B) (hu : B < 1) (hl : R + (P - R) * B ≤ c)
    (hc : c ≤ P) (hr : 0 < r) (hs : r < s) (hz : s < 1)
    (ha : 0 < rate w R P B) (hy : 0 ≤ loss w R P)
    (hh : rate w R P B ≤ H) (hf : rate w R P B * cover w R P B ≤ H * g)
    (ht : loss w R P * (1 - c) ≤ (1 - r) * (1 - s))
    (h₀ : min 1 (rate w R P B) * c * R < r * s)
    (h₂ : min 1 (rate w R P B) * c + H * U < s)
    (h₃ : B + r + (1 - c) * g < U) : False := by
  have hp : P < 1 := by linarith only [h₁,hR]
  exact (strict_bill ha hy hr hs hz hc hp h₀
    (join ha hh hb hr (hc.trans_lt hp) hf h₃ h₂) ht).not_ge
      (bound hR hP h₁ hw hb hu hl hc)

end SPR.N9.Triangle
end
