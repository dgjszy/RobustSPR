import SPR.N9.Billing.Slopes
import SPR.N9.Billing.Balance

/-!
# First and second stationarity on the same normalized sheet
-/

namespace SPR.N9.Billing

noncomputable section

open Polynomial Normal SplitGain PolePair

namespace Site

variable (S : Site)


open SPR.N8.Fourth (Rate)
open SPR.N8.Middle (slope)

def ℓ := 1 / (S.t - S.B)
def fee := (S.base - S.p) * S.M + S.g 0 + (S.t * S.eRate S.a - 1) * (S.even S.a / S.g₀)

theorem ℓp : 0 < S.ℓ := one_div_pos.mpr (sub_pos.mpr S.Bt)
theorem ℓeq : (S.t - S.B) * S.ℓ = 1 := mul_one_div_cancel (sub_pos.mpr S.Bt).ne'

theorem ℓ_value : S.eRate S.b + S.g S.B = S.ℓ := by
  have h₀ := (hasDerivAt_id' S.b).const_sub S.L.s
  have h₁ := S.eRate_ok S.bpos (S.L.bu S.mark)
  have h₂ := S.at_second
  unfold Rate at h₁ h₂
  have he := S.K_min.2.hasDerivAt_eq_zero (h₂.sub (h₀.mul h₁))
  rw [S.sb,S.kvalue] at he
  apply mul_left_cancel₀ (sub_pos.mpr S.Bt).ne'
  rw [S.ℓeq]
  apply mul_right_cancel₀ S.ebp.ne'
  linarith only [he]

theorem M_paid : S.M = 1 - (1 + S.B * S.ℓ) * S.Y * S.total S.B := by
  have h₁ := S.gp
  have h₂ := S.ebp
  have h₃ := S.kvalue.symm.trans S.at_b
  have h₄ : 1 + S.B * S.ℓ = S.t * S.ℓ := by linarith only [S.ℓeq]
  rw [S.M_form,h₄,Y]
  congr 1
  field_simp
  linear_combination -S.t * S.even S.a * S.even S.b * S.ℓeq + S.t * S.even S.a * S.ℓ * h₃

theorem first_order : S.odd S.a / S.g₀ = S.fee + S.M * slope S.O S.a := by
  have h₀ := (hasDerivAt_id' S.a).const_sub S.L.s
  have h₁ := (hasDerivAt_id' S.a).const_sub S.L.c
  have h₂ := S.eRate_ok S.L.ap S.L.au
  have h₃ := S.oRate
  have h₄ := S.at_first
  unfold Rate at h₂ h₃ h₄
  have he := S.P_min.2.hasDerivAt_eq_zero ((h₄.sub (h₀.mul h₂)).sub (h₁.mul h₃))
  change S.g₀ * (-S.g 0) - (-1 * S.even S.a + S.t * (S.even S.a * S.eRate S.a)) -
    (-1 * S.odd S.a + S.C * (S.odd S.a * (S.base - S.p + slope S.O S.a))) = 0 at he
  have hp := S.gp
  rw [fee,M]
  field_simp
  linarith only [he]

theorem fee_bound : S.fee ≤ S.odd S.a / S.g₀ := by
  rw [S.first_order]
  exact le_add_of_nonneg_right (mul_nonneg S.Mp.le (S.oWidth.slope_nonneg S.L.ap))

end Site

end
end SPR.N9.Billing

