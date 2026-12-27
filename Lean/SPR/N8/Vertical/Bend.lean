import SPR.N8.Vertical.Gain
import SPR.N8.Horizontal.RightLoss

/-!
# Bringing the two outer heights together
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Horizontal.Scale (cut_pos)

namespace Full

variable (F : Full)

theorem twice : 2 * (F.w - F.h) ≤ F.f - F.r := by
  apply le_of_mul_le_mul_left _ F.hp
  apply le_of_mul_le_mul_left _ F.hp
  linarith only [F.side,mul_nonneg F.rp.le (sq_nonneg (F.w-F.h)),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr F.hr.le) F.hp.le) (sub_nonneg.mpr F.hw.le)]

theorem bend {μ : ℝ} (hm : 0 ≤ μ) (ht : μ < 1) :
    (1 - F.f) * (1 - F.h * μ) ^ 2 ≤ (1 - F.r) * (1 - F.w * μ) ^ 2 := by
  have h₁ := sub_pos.mpr F.rt
  have h₂ := cut_pos F.hp F.ht ht.le
  have h₃ : (1-F.r)*μ ≤ 1-F.h*μ := by
    linarith only [ht,mul_nonneg (sub_nonneg.mpr F.hr.le) hm]
  have h₄ := mul_le_mul h₃ F.twice
    (mul_nonneg (by norm_num) (sub_nonneg.mpr F.hw.le)) h₂.le
  linarith only [mul_le_mul_of_nonneg_left h₄ h₂.le,
    mul_nonneg h₁.le (sq_nonneg ((F.w-F.h)*μ))]

end Full

end
end SPR.N8.Vertical

