import SPR.N8.TailPeak.Bend

/-!
# Maximization of a ratio of two affine functions
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five

namespace Point

variable (P : Point)

theorem ends {Z m : ℝ} (hz : P.A < Z) :
    ∃ b, 1 ≤ b ∧ b < P.A ∧
    (Z - 1) * (Z - P.B) * P.cap m P.B P.gap ≤ (Z - b) * P.cap m b (b - 1) * (Z - P.B + P.gap) := by
  have hp := sub_pos.mpr (P.BA.trans hz)
  have hx := sub_pos.mpr (P.Ap.trans hz)
  have hh : 1 < P.B := (((P.Jp.trans P.JR).trans P.RC).trans P.CH).trans
    (P.HI.trans P.IB)
  let y := 2*(m+P.B-P.p₀+P.ℓ)
  by_cases h : y*(Z-P.B) ≤ P.cap m P.B 0
  · refine ⟨1,le_rfl,P.Ap,?_⟩
    have he := mul_le_mul_of_nonneg_right h (mul_pos hx P.gap_p).le
    unfold y cap at he
    unfold cap
    linarith only [he]
  · refine ⟨P.B,hh.le,P.BA,?_⟩
    have he := mul_le_mul_of_nonneg_right (not_le.mp h).le
      (mul_pos hp (sub_pos.mpr P.gap_b)).le
    unfold y cap at he
    unfold cap
    linarith only [he]

theorem loss {Z : ℝ} (hz : P.A < Z) :
    (Z - P.B) * (Z - P.B + P.gap) ≤ (Z - P.R) * (Z - P.H) := by
  unfold gap
  linarith only [mul_pos (sub_pos.mpr (P.BA.trans hz)) (show 0 < 2*P.B-P.I-P.C by
      linarith only [P.IB,P.HI,P.CH]),
    mul_pos (sub_pos.mpr (P.RC.trans (P.CH.trans (P.HI.trans P.IB))))
      (sub_pos.mpr (P.HI.trans P.IB))]

end Point

end
end SPR.N8.TailPeak
