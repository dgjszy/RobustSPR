import SPR.N8.Envelope.Budget
import SPR.N8.Envelope.Large

/-!
# The combined early surplus when the even root is close
-/

namespace SPR.N8.Envelope

noncomputable section

namespace Scene.Valid

variable {S : Scene} (h : S.Valid)

include h

theorem gamma : 1 + S.B < S.γ := by
  have he := h.jp
  unfold J at he
  linarith only [he, h.oy]

theorem debtHigh : S.debt < S.c * S.Ω := by
  have hj : S.δ - S.Y < S.c := by rw [dc S]; linarith only [h.oy]
  refine h.costLimit.trans_lt ?_
  linarith only [mul_lt_mul_of_pos_left hj h.jp, mul_le_mul_of_nonneg_left h.op h.cp.le]

theorem debtGap :
    S.B * (S.γ - S.i) * (S.γ + S.a) < S.debt * (S.γ + S.a + S.δ - S.i) := by
  have he := h.debtCost
  unfold debt at he ⊢
  linarith only [he]

theorem earlyBound {t : ℝ} (hc : S.c < 1) (_ht : 0 ≤ t) (hi : t ≤ S.i)
    (hj : S.i - S.B ≤ t) :
    S.B * (1 - t) * ((1 + S.a) / (3 + S.a - t)) < S.debt := by
  have hg := zero_lt_one.trans h.og
  have ha := h.ap
  have hb := h.bp
  have hp := sub_pos.mpr (hi.trans_lt h.io)
  have hd := sub_pos.mpr (h.ineq.trans h.nd)
  have hd' : 0 < 3 + S.a - t := by linarith only [ha, hp]
  have hh := add_pos (add_pos hg ha) hd
  have hx : S.δ - S.i < 2 - t := by rw [dc S]; linarith only [hc, hi]
  have h₁ : (1 + S.a) / (3 + S.a - t) < (S.γ + S.a) / (S.γ + S.a + (S.δ - S.i)) := by
    rw [div_lt_div_iff₀ hd' hh]
    linarith only [mul_lt_mul_of_pos_left hx (add_pos zero_lt_one ha),
      mul_pos (sub_pos.mpr h.og) (show 0 < 2 - t by linarith only [hp])]
  have h₂ : 1 - t < S.γ - S.i := by linarith only [h.gamma, hj]
  refine lt_trans (mul_lt_mul_of_pos (mul_lt_mul_of_pos_left h₂ hb) h₁
    (mul_pos hb hp) (div_pos (add_pos hg ha) hh)) ?_
  rw [← mul_div_assoc, div_lt_iff₀ hh]
  linarith only [h.debtGap]

theorem earlyLarge (hc : S.c < 1) (ht : S.i ≤ S.B) : S.i < 3 * S.debt := by
  have hh := h.earlyBound hc le_rfl h.ip.le (sub_nonpos.mpr ht)
  rw [← mul_div_assoc, div_lt_iff₀ (by linarith only [h.ap])] at hh
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 3 + S.a by have ha := h.ap; positivity)
  linarith only [hh, ht, mul_le_mul_of_nonneg_right ht h.ap.le, mul_pos h.ip h.ap]

theorem earlySmall {t : ℝ} (hc : S.c < 1) (ht : 0 < t) (he : S.i - S.B = t)
    (ha : S.a ≤ 7 / 5) : S.i < 3 * (S.debt + S.ε) := by
  have hi : t ≤ S.i := by linarith only [h.bp, he]
  have hp := sub_pos.mpr (hi.trans_lt h.io)
  have hh := h.earlyBound hc ht.le hi he.le
  have hu : t < S.a := he ▸ h.alpha
  have hv : (1 + t) / 3 ≤ (1 + S.a) / (3 + S.a - t) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith only [hu])]
    linarith only [mul_pos (sub_pos.mpr hu) (show 0 < 2 - t by linarith only [hp])]
  have h₁ := (mul_le_mul_of_nonneg_left hv (mul_pos h.bp hp).le).trans_lt hh
  have h₂ : S.B * t ≤ 1 / 4 := by
    have hk : S.B + t < 1 := by linarith only [he, h.io]
    linarith only [sq_nonneg (S.B - t), mul_pos (sub_pos.mpr hk)
      (add_pos zero_lt_one (add_pos h.bp ht))]
  have h₃ : 5 * t ≤ 12 * S.ε := by
    linarith only [he, h.gain, mul_le_mul_of_nonneg_left ha h.ep.le]
  linarith only [h₁, mul_le_mul_of_nonneg_right h₂ ht.le, h₃, he]

theorem earlyWide {t : ℝ} (hc : S.c < 1) (ht : 0 < t) (he : S.i - S.B = t)
    (ha : 7 / 5 ≤ S.a) : S.i < 3 * S.debt := by
  have hi : t ≤ S.i := by linarith only [h.bp, he]
  have hp := sub_pos.mpr (hi.trans_lt h.io)
  rcases le_total (S.i / 5) t with h₀|h₀
  · have h₁ : 7 / 5 * t < S.T := by
      have hs := h.loss
      rw [he] at hs
      exact (mul_le_mul_of_nonneg_right ha ht.le).trans_lt hs
    have h₂ : 12 / 5 < S.γ + S.a := by linarith only [h.og, ha]
    have h₃ : S.δ - S.i < 2 := by rw [dc S]; linarith only [hc, h.ip]
    linarith only [h₀, h.debtCost, mul_lt_mul_of_pos h₁ h₂ (by positivity) (by linarith only [h₂]),
      mul_lt_mul_of_pos_left h₃ h.debtPos, h.ip]
  · have h₁ := h.earlyBound hc ht.le hi he.le
    have h₂ : 6 / 11 ≤ (1 + S.a) / (3 + S.a - t) := by
      rw [le_div_iff₀ (by linarith only [hp, ha])]
      linarith only [ha, ht]
    have h₃ := (mul_le_mul_of_nonneg_left h₂ (mul_pos h.bp hp).le).trans_lt h₁
    have h₄ : 4 * S.i / 5 ≤ S.B := by linarith only [he, h₀]
    have h₅ : 4 / 5 < 1 - t := by linarith only [h₀, h.io]
    linarith only [h₃, mul_le_mul h₄ h₅.le (by norm_num) h.bp.le, h.ip]

/-- A single gain loss covers both the scaled slope and the stronger
small - z slope. -/
theorem surplus (hc : S.c < 1) : S.i < 3 * (S.c * S.Ω + S.ε) := by
  rcases le_or_gt S.i S.B with hi|hi
  · linarith only [h.earlyLarge hc hi, h.debtHigh, h.ep]
  rcases le_total S.a (7 / 5) with ha|ha
  · linarith only [h.earlySmall hc (sub_pos.mpr hi) rfl ha, h.debtHigh]
  · linarith only [h.earlyWide hc (sub_pos.mpr hi) rfl ha, h.debtHigh, h.ep]

end Scene.Valid

end
end SPR.N8.Envelope
