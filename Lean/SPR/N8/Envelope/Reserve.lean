import SPR.N8.Envelope.Coordinates

/-!
# The even - width budget in the common scale
-/

namespace SPR.N8.Envelope

noncomputable section

open Reverse567

namespace Axis

variable {B : Frame} {w : ℝ} (P : B.Pivot w) (H : B.Data) (C : B.Coefficients)

private theorem increasing {a b y : ℝ} (hw : 0 < w) (ha : 0 < a) (hab : a < b) (hy : 0 < y) :
    (a ^ 2 + a * y + y ^ 2) / (w + a + y) < (b ^ 2 + b * y + y ^ 2) / (w + b + y) := by
  have hb := ha.trans hab
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_pos (sub_pos.mpr hab)
    (show 0 < (a + b + y) * w + (a + b) * y + a * b by positivity)]

include P

theorem adjust :
    (1 + (read B w).K) * (B.x - w) < (B.i ^ 2 + B.i * B.Y + B.Y ^ 2) / B.unitK w := by
  rw [K P, Frame.unitK]
  have h₁ := increasing P.pw B.xp B.xY P.pw
  have h₂ := increasing P.pw P.pw P.wi B.Yp
  apply lt_trans _ h₂
  convert h₁ using 1 <;> congr 1 <;> ring

include C

/-- The lower comparison point replaces the two moving earlier roots
successively. Only the positive reserve multiplies the comparison. -/
theorem reserve :
    (1 + (read B w).K) * ((read B w).Ω - (read B w).J) ≤
      (read B w).J * ((read B w).δ - (read B w).Y) - (read B w).debt := by
  have ht := scale P
  have hf := B.fp
  have hu := P.Kpos
  have hh := mul_le_mul_of_nonneg_right (adjust P).le (C.reserveNN P)
  rw [div_mul_eq_mul_div, le_div_iff₀ hu] at hh
  rw [excess P, debt P, δ P, J (B := B) (w := w)]
  change _ ≤ _ * (_ - (B.Y - w) / (B.x - w)) - _
  rw [← sub_div, sub_sub_sub_cancel_right]
  field_simp
  apply le_of_mul_le_mul_left _ hu
  linarith only [hh, C.upper P]

theorem op : (read B w).J ≤ (read B w).Ω := by
  rw [← sub_nonneg, excess P]
  exact div_nonneg (C.reserveNN P) (mul_pos B.fp (scale P)).le

omit C

include H

theorem debtCost :
    (read B w).T * ((read B w).γ + (read B w).a) <
      (read B w).debt * ((read B w).δ - (read B w).i) := by
  have ht := scale P
  rw [debt P, δ P, i P]
  dsimp only [read]
  rw [← add_div, sub_add_sub_cancel, ← sub_div, sub_sub_sub_cancel_right]
  field_simp
  exact H.debtCost

omit P in
theorem gap : 0 < B.gapE := by
  have hf := mul_pos (sub_pos.mpr B.αρ) (sub_pos.mpr (B.αρ.trans B.ρπ))
  have hd := H.debtPos
  rw [Frame.debt, Frame.firstLoss, sub_pos] at hd
  exact pos_of_mul_pos_left (hf.trans hd) (sub_pos.mpr B.iγ).le

omit H

theorem loss : (read B w).a * ((read B w).i - (read B w).B) < (read B w).T := by
  have ht := scale P
  rw [i P]
  dsimp only [read, Frame.gapE, Frame.firstLoss]
  field_simp
  linarith only [mul_pos (sub_pos.mpr (B.ρπ.trans P.pπ)) (sub_pos.mpr P.pπ)]

theorem alpha : (read B w).i - (read B w).B < (read B w).a := by
  rw [i P]
  dsimp only [read, Frame.gapE]
  rw [← sub_div, div_lt_div_iff_of_pos_right (scale P)]
  linarith only [B.ρπ, P.pπ]

end Axis

end
end SPR.N8.Envelope
