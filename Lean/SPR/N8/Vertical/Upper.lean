import SPR.N8.Vertical.Moving

/-!
# Increasing the pole height in the right-window rebate
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Horizontal (Frame quadAt product_less)
open Projection

namespace Full

variable (F : Full)

theorem upper_test {S μ : ℝ} (hs : F.s ≤ S) (hh : S ≤ 1)
    (hp : 0 < μ) (ht : μ < 1)
    (he : F.minimum μ < 4 * μ * (1 - F.w * μ) ^ 2 * F.rebate₀ μ) :
    (1 + F.a * F.k) * (1 - S * μ) ^ 3 * (1 + F.k * μ) <
      4 * μ * (1 - F.w * μ) ^ 2 * (1 - F.τ * (S * μ)) := by
  have hu := mul_le_mul_of_nonneg_right hs hp.le
  have h₁ := sub_pos.mpr ((mul_le_of_le_one_left hp.le hh).trans_lt ht)
  have h₂ := Horizontal.Scale.cut_pos F.sp F.st ht.le
  have h₃ : F.rebate₀ μ*(1-S*μ) ≤ (1-F.τ*(S*μ))*(1-F.s*μ) := by
    unfold rebate₀
    linarith only [mul_nonneg (sub_nonneg.mpr F.tt.le) (sub_nonneg.mpr hu)]
  have hn := ((mul_pos (F.cash hp.le ht.le) h₁).le.trans h₃)
  have h₄ := mul_le_mul h₃ (pow_le_pow_left₀ h₁.le (sub_le_sub_left hu 1) 2) (sq_nonneg _) hn
  have h₅ := mul_le_mul_of_nonneg_left h₄
    (show 0 ≤ 4*μ*(1-F.w*μ)^2 by positivity)
  apply lt_of_mul_lt_mul_right _ (pow_nonneg h₂.le 3)
  have hh' := mul_lt_mul_of_pos_right he (pow_pos h₁ 3)
  unfold minimum at hh'
  refine lt_of_lt_of_le (lt_of_eq_of_lt ?_ hh') (le_trans (le_of_eq ?_) (le_trans h₅ (le_of_eq ?_)))
  all_goals simp only [pow_succ,pow_zero,one_mul,mul_comm,mul_left_comm,mul_assoc]

end Full

end
end SPR.N8.Vertical
