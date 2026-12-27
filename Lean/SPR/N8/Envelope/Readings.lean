import SPR.N8.Envelope.Validity
import SPR.N8.Envelope.Budget
import SPR.N8.Envelope.Slope

/-!
# Simultaneous physical prices before the common enlargement
-/

namespace SPR.N8.Envelope

noncomputable section

open Reverse567

namespace Axis

variable {B : Frame} {w : ℝ} (P : B.Pivot w) (H : B.Data) (C : B.Coefficients)

include P C

theorem xFactor :
    ((read B w).c + (read B w).Ω) / ((read B w).δ + (read B w).Ω) ≤
      (B.O - B.x) / (B.O - w) := by
  have ht := scale P
  have hf := B.fp
  have ho := sub_pos.mpr (P.wi.trans B.iO)
  rw [sum P, c]
  dsimp only [read]
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr C.even4) ht.le]

include H

/-- Keep χ, since the short-distance comparison uses the surplus at x. -/
theorem xPrice : (read B w).Xprice ≤ B.m w B.x := by
  have ht := scale P
  have hy := sub_pos.mpr (P.wi.trans B.iY)
  have hn := sub_pos.mpr (wn P)
  have hc := sub_pos.mpr B.xn
  have hx := sub_pos.mpr B.xk
  have hz := sub_pos.mpr B.xY
  have hi := sub_pos.mpr B.ix
  have he := H.xExact P
  rw [P.identity B.xh.ne' B.xl] at he
  have h₁ := zero_lt_one.trans (H.chi P B.ix)
  have h₂ := P.oddPos
  have h₃ : (read B w).k - 1 = (B.k - B.x) / (B.x - w) := by
    dsimp only [read]
    field_simp
    ring
  have h₄ : (read B w).Y - 1 = (B.Y - B.x) / (B.x - w) := by
    dsimp only [read]
    field_simp
    ring
  rw [Scene.Xprice, h₃, h₄, n P]
  have h₅ : 1 + (read B w).ε = B.χ w B.x := add_sub_cancel _ _
  rw [h₅]
  have h₆ : 0 < (read B w).H := div_pos hi ht
  have h₇ : 0 < (read B w).z := div_pos hc ht
  have h₈ : 0 < (read B w).bx := h₂
  have h₉ := mul_le_mul_of_nonneg_left (xFactor P C)
    (show 0 ≤ (B.Y - B.x) / (B.x - w) * ((read B w).H / ((B.k - B.x) / (B.x - w))) *
      (read B w).bx by positivity)
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₉
    (show 0 ≤ (B.n - w) / (B.x - w) / (read B w).z by positivity)) h₁.le
  refine le_of_le_of_eq (add_le_add_right hh _) ?_
  dsimp only [read, Frame.m]
  have ho := sub_pos.mpr (P.wi.trans B.iO)
  field_simp at he ⊢
  linarith only [he]

omit C H

theorem rate :
    (read B w).bn * (read B w).n / ((read B w).δ + (read B w).Ω) = B.rate w B.n := by
  have ht := scale P
  have hn := sub_pos.mpr (wn P)
  have hf := B.fp
  have hg := B.gp
  have ho := sub_pos.mpr (P.wi.trans B.iO)
  have he := sub_pos.mpr B.ηn
  rw [sum P, n P]
  dsimp only [read, Frame.oddRatio, Frame.rate]
  field_simp

theorem terminal : (read B w).terminal < B.crossingCost w := by
  have ht := scale P
  have hk := sub_pos.mpr B.kn
  rw [Scene.terminal, rate P, δ P, n P, Frame.crossingCost]
  refine lt_of_eq_of_lt ?_ (lt_add_of_pos_right _ P.extra)
  dsimp only [read]
  simp only [← sub_div, sub_sub_sub_cancel_right]
  field_simp

end Axis

end
end SPR.N8.Envelope
