import SPR.N9.Billing.Core
import SPR.N9.Billing.Envelope

/-!
# The low term in the case where p dominates V
-/

namespace SPR.N9.Billing

noncomputable section

open Polynomial Normal SplitGain PolePair

namespace Site

variable (S : Site)


theorem m_large (hp : S.V ≤ S.p) : S.M / S.B ≤ S.m := by
  apply S.m_bound.le.trans
  rw [div_le_iff₀ (mul_pos S.pp S.upos)]
  have h₁ := mul_pos S.δp (sub_pos.mpr S.V1)
  rw [δ] at h₁
  have h₂ : 2 * S.p * (1 + S.B * S.p) ≥ (1 + S.B) * S.V * (1 + S.p) := by
    have h₀ : 0 < 2 + 2 * S.B * (S.p + S.V) - (1 + S.B) * S.V := by
      linarith only [S.V1,S.Vp,mul_pos S.Bp S.Vp,mul_pos S.Bp S.pp]
    linarith only [mul_nonneg (sub_nonneg.mpr hp) h₀.le,mul_pos S.Vp h₁]
  have h₃ := S.t_lt
  rw [t₀] at h₃
  have h₄ := mul_lt_mul_of_pos_right h₃ (mul_pos S.Vp (add_pos one_pos S.pp))
  have h₅ : S.t * S.V * (1 + S.p) ≤ S.p * (1 + S.B * S.p) := by linarith only [h₂,h₄]
  linarith only [mul_le_mul_of_nonneg_left h₅ S.mp.le]

theorem pay_large (hp : S.V ≤ S.p) : S.p - S.V ≤ S.cp (S.V - S.r) S.t := by
  have hr : -S.V ≤ S.V - S.r := by
    linarith only [S.r_bound,mul_lt_mul_of_pos_right S.x1 S.Vp]
  have ht : S.δ / 2 ≤ 1 - S.t := by
    have he := S.t_lt
    rw [t₀] at he
    rw [δ]
    linarith only [he]
  have hj : 0 ≤ S.p * (S.p - S.V) + (1 - S.p) * S.V / 2 := by
    rcases le_total S.p 1 with h|h
    · exact add_nonneg (mul_nonneg S.pp.le (sub_nonneg.mpr hp))
        (div_nonneg (mul_nonneg (sub_nonneg.mpr h) S.Vp.le) (by norm_num))
    linarith only [h,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hp),
      sub_pos.mpr S.V1,mul_nonneg (sub_nonneg.mpr h) (sub_pos.mpr S.V1).le,S.V1]
  rw [cp,le_div_iff₀ S.upos]
  have he : 1 + S.B * S.p = 1 + (1 - S.δ) * S.p := by rw [δ]; ring
  rw [he]
  linarith only [mul_nonneg S.δp.le hj,mul_le_mul_of_nonneg_left hr (mul_pos S.pp S.δp).le,
    mul_le_mul_of_nonneg_right ht (mul_pos (add_pos one_pos S.pp) S.Vp).le]

theorem charge_large (hp : S.V ≤ S.p) :
    S.A₀ * (S.M / S.B) ≤ S.m * S.V + max 0 (S.e - S.n) := by
  have h₁ := S.m_large hp
  have h₂ := (div_pos S.Mp S.Bp).le
  have h₃ := mul_le_mul (le_max_right 0 (S.e - S.n)) (h₁.trans S.m1.le) h₂ (le_max_left _ _)
  rw [A₀]
  linarith only [h₃,mul_le_mul_of_nonneg_left h₁ S.Vp.le]

end Site

end
end SPR.N9.Billing

