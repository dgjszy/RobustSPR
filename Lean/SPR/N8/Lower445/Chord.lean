import SPR.N8.Bridge112.First

/-!
# Two late factors retained when comparing negative quartic readings
-/

namespace SPR.N8.Lower445

noncomputable section

open General General.RadiusBound


open Bridge112

variable (P : Positions)

private theorem part {a b x y : ℝ} (hab : a < b) (hbx : b < x) (hxy : x ≤ y) :
    x - b ≤ (x - a) * ((y - b) / (y - a)) := by
  rw [← mul_div_assoc, le_div_iff₀ (sub_pos.mpr ((hab.trans hbx).trans_le hxy))]
  linarith only [mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr hxy)]

/-- The point compared with w may be the first weak even root or
the preceding contact. In particular the factor two is preserved. -/
theorem attenuation {a b k : ℝ} (ha : P.τ < a) (hab : a < b) (hb : b < P.i)
    (hk : k * P.low a < P.low b) :
    k * (a - P.τ) < (b - P.τ) * ((P.d - b) / (P.d - a)) * ((P.z - b) / (P.z - a)) := by
  have hα := P.first.trans ha
  have hk' := hb.trans (P.ix.trans P.xk)
  have hn := hb.trans (P.ix.trans P.xn)
  have h₁ : b - P.α ≤ (a - P.α) * ((b - P.τ) / (a - P.τ)) := by
    rw [← mul_div_assoc, le_div_iff₀ (sub_pos.mpr ha)]
    linarith only [mul_pos (sub_pos.mpr hab) (sub_pos.mpr P.first)]
  have h₂ := part hab hb P.id
  have h₃ := part hab hk' P.kz.le
  have h₄ := (sub_lt_sub_left hab P.n).le
  have y₁ := sub_pos.mpr (hα.trans hab)
  have y₂ := sub_pos.mpr hb
  have y₃ := sub_pos.mpr hk'
  have y₄ := sub_pos.mpr hn
  have h₅ := mul_le_mul h₁ h₂ y₂.le (y₁.le.trans h₁)
  have h₆ := mul_le_mul h₅ h₃ y₃.le ((mul_pos y₁ y₂).le.trans h₅)
  have hh := mul_le_mul h₆ h₄ y₄.le ((mul_pos (mul_pos y₁ y₂) y₃).le.trans h₆)
  have hp : 0 < P.low a := mul_pos (mul_pos (mul_pos (sub_pos.mpr hα)
    (sub_pos.mpr (hab.trans hb))) (sub_pos.mpr (hab.trans hk')))
    (sub_pos.mpr (hab.trans hn))
  have hu := hk.trans_le hh
  apply lt_of_mul_lt_mul_left _ hp.le
  refine lt_of_eq_of_lt (by ring : P.low a * (k * (a - P.τ)) =
    k * P.low a * (a - P.τ)) ((mul_lt_mul_of_pos_right hu (sub_pos.mpr ha)).trans_eq ?_)
  have ht := div_mul_cancel₀ (b - P.τ) (sub_pos.mpr ha).ne'
  unfold Positions.low
  linear_combination (a - P.α) * (P.i - a) * (P.k - a) * (P.n - a) *
    ((P.d - b) / (P.d - a)) * ((P.z - b) / (P.z - a)) * ht

end
end SPR.N8.Lower445
