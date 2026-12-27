import SPR.N9.TwinFee.Ends

/-!
# First estimate for the full effect of the three poles
-/
namespace SPR.N9.TwinFee
noncomputable section

variable {u U Δ a b w h B F P Q : ℝ}

theorem principal (ha : 0 < a) (hab : a ≤ b) (hh : 0 ≤ h)
    (hu : b ≤ U) (hf : 1 ≤ F) (he : F = a * (B + b)) (hb : 0 ≤ B) :
    F * (1 + h / b) ≤ (h + a) * (U + B) ∧
    F * (1 + h / b) * (1 - b^2) ≤ (h + a) * B := by
  have bpos := ha.trans_le hab
  have fp : 0 < F := by linarith
  have fac : a * (1 + h / b) ≤ h + a := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hab hh]
  constructor
  · calc
      _ = a * (1 + h / b) * (b + B) := by rw [he]; ring
      _ ≤ _ := mul_le_mul fac (add_le_add_left hu _) (by positivity) (by positivity)
  have haux : F * (1 - b^2) ≤ a * B := by
    linarith only [he,mul_le_mul_of_nonneg_right hab bpos.le,
      mul_le_mul_of_nonneg_right hf (sq_nonneg b)]
  calc
    _ = F * (1 - b^2) * (1 + h / b) := by ring
    _ ≤ a * B * (1 + h / b) := by gcongr
    _ = a * (1 + h / b) * B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right fac hb

theorem unsplit (hu : 0 < u) (hd : 0 < Δ) (hx : U = u + Δ)
    (hw : 0 ≤ w) (heq : h + a = u + w) (ha : 0 < a) (hab : a ≤ b)
    (hh : 0 ≤ h) (hub : b ≤ U) (hf : 1 ≤ F) (he : F = a * (B + b))
    (hb : 0 ≤ B) (hp : 0 ≤ P) (hq : P ≤ Q) :
    F * (1 + h / b) * (1 + (1 - b^2) * U * P) ≤
    u * U * toll w B (1 / U + P) (1 / u + U / u * Q) Δ := by
  have hU := (ha.trans_le hab).trans_le hub
  obtain ⟨h₀,h₁⟩ := principal ha hab hh hub hf he hb
  rw [paid hu hU hd hx heq]
  have hQ := hp.trans hq
  have hP := sub_nonneg.mpr hq
  linarith only [h₀,mul_le_mul_of_nonneg_right h₁ (mul_nonneg hU.le hp),
    show 0 ≤ w * U^2 * Q by positivity,
    show 0 ≤ B * (w * U^2 * ((Q - P) / Δ)) by positivity]

end
end SPR.N9.TwinFee
