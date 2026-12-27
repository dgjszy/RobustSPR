import SPR.N9.Narrow.Weight
import SPR.N9.Narrow.Tax

/-!
# The common high pair can be substituted before the first relaxation
-/

namespace SPR.N9.Billing

noncomputable section

open SplitGain PolePair Normal

namespace Site

variable (S : Site)


def restored := 1 - (1 + S.B * (S.eRate S.b + S.adjusted)) * S.Y * S.total S.B

theorem joint_le :
    S.joint S.f₀ - S.tax * S.restored ≤ S.basic S.f₀ - S.tax * S.M := by
  have h₁ := mul_le_mul_of_nonneg_right S.margin (sub_nonneg.mpr S.adjust)
  have h₂ := mul_le_mul_of_nonneg_left S.mixed (S.γp S.f₀V).le
  rw [joint,restored,basic,S.M_paid,← S.ℓ_value]
  unfold γ at *
  linarith only [h₁,h₂,S.initial]

theorem combined :
    S.core S.f₀ S.t₀ - S.tax * (S.restored / S.B) - S.m * S.supplement < 0 := by
  have h := div_le_div_of_nonneg_right S.joint_le S.Bp.le
  rw [sub_div,sub_div,mul_div_assoc S.tax,mul_div_assoc S.tax] at h
  have hj : S.joint S.f₀ / S.B = S.core S.f₀ S.t₀ + S.direct := by
    rw [S.identity_cost S.f₀ S.t₀,← mul_add,mul_div_cancel_left₀ _ S.Bp.ne']
    rfl
  rw [hj] at h
  linarith only [h,S.still_neg]

end Site

end
end SPR.N9.Billing

