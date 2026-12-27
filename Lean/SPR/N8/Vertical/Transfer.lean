import SPR.N8.Vertical.Bend

/-!
# Cancelling the upper odd root before the right-window estimate
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Horizontal (Frame quadAt product_less)
open Projection

namespace Full

variable (F : Full)

open Horizontal.Scale (cut_pos)

theorem shift₁ {μ : ℝ} (hm : μ ≤ 1) :
    (1 - F.s * F.A * μ) * (1 - F.s * F.O) ≤ (1 - F.s * F.P) * (1 - F.s * F.O * μ) := by
  have ht := mul_nonneg (mul_nonneg F.sp.le (sub_nonneg.mpr F.ao.le))
    (sub_nonneg.mpr hm)
  have he := (mul_lt_of_lt_one_right F.sp F.ot).trans F.st
  have hv := sub_nonneg.mpr ((mul_le_of_le_one_right (mul_pos F.sp F.OP).le hm).trans he.le)
  linarith only [ht,mul_nonneg (mul_nonneg F.sp.le (sub_nonneg.mpr F.pa.le)) hv]

theorem shift₂ {μ : ℝ} (hm : 0 ≤ μ) (ht : μ ≤ 1) :
    (1 - F.s * F.A * μ) * (1 - F.s * μ) ≤
      (1 - F.s * F.I * μ) * (1 - F.τ * (F.s * μ)) := by
  have hu := mul_nonneg F.sp.le hm
  have h₁ := mul_nonneg (mul_nonneg (sub_nonneg.mpr F.ti.le) hu)
    (cut_pos F.sp F.st ht).le
  have h₂ := mul_nonneg (mul_nonneg (sub_nonneg.mpr F.it.le) hu)
    (sub_nonneg.mpr F.tt.le)
  linarith only [h₁,h₂]

def factor (μ : ℝ) := (1-F.s*F.I*μ)*(1-F.s*F.P)

set_option maxHeartbeats 500000 in
-- Reorder the four separately controlled factors.
theorem saved {μ : ℝ} (hm : 0 ≤ μ) (ht : μ ≤ 1) :
    (1 - F.s * F.A * μ) ^ 2 * (1 - F.s * F.B * μ) ^ 2 * (1 - F.s * F.O) ^ 3 *
      (1 - F.s * μ) ^ 2 ≤ F.factor μ * (1 - F.s * F.O * μ) ^ 4 * (1 - F.τ * (F.s * μ)) := by
  have he := (mul_lt_of_lt_one_right F.sp F.ot).trans F.st
  have hx := cut_pos (mul_pos F.sp F.OP) he ht
  have ha := cut_pos (mul_pos F.sp F.AP) ((mul_lt_of_lt_one_right F.sp F.At).trans F.st) ht
  have hb := cut_pos (mul_pos F.sp F.bp) ((mul_lt_of_lt_one_right F.sp F.Bt).trans F.st) ht
  have ho := sub_pos.mpr he
  have hs := cut_pos F.sp F.st ht
  have h₁ := mul_le_mul (F.shift₁ ht) (F.shift₂ hm ht) (by positivity)
    ((mul_pos ha ho).le.trans (F.shift₁ ht))
  have h₂ : (1-F.s*F.O)^2*(1-F.s*μ) ≤ (1-F.s*F.O*μ)^3 := by
    rw [pow_succ _ 2]
    exact mul_le_mul (pow_le_pow_left₀ ho.le
      (sub_le_sub_left (mul_le_of_le_one_right (mul_pos F.sp F.OP).le ht) 1) 2)
      (sub_le_sub_left (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right F.sp.le F.ot.le) hm) 1) hs.le (sq_nonneg _)
  have h₃ := (mul_le_of_le_one_right (mul_nonneg (sq_nonneg (1-F.s*F.O)) hs.le)
    (pow_le_one₀ (n := 2) hb.le (sub_le_self _ (mul_nonneg
      (mul_pos F.sp F.bp).le hm)))).trans h₂
  have hh := mul_le_mul h₁ h₃ (by positivity) (le_trans (by positivity) h₁)
  unfold factor
  simp only [pow_succ,pow_zero,one_mul] at hh ⊢
  convert hh using 1 <;> ac_rfl

end Full

end
end SPR.N8.Vertical
