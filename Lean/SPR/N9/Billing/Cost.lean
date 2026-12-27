import SPR.N9.Billing.PayR
import SPR.N9.Billing.PayS

/-!
# A dimensionless strict necessary inequality for every lower estimate of F
-/

namespace SPR.N9.Billing

noncomputable section

open Polynomial Normal SplitGain PolePair

namespace Site

variable (S : Site)


def A₀ := S.V + S.e - S.n

def basic (f : ℝ) :=
  S.eRate S.a + S.g 0 - S.δ * (1 - S.B * f) * S.ℓ - S.B * f

def charge (f : ℝ) :=
  S.basic f / S.B - S.A₀ * (S.M / S.B) - S.m * S.t * S.V * (1 + S.p) / (1 + S.B * S.p)

theorem gamma : S.Γ = 1 - S.t * S.F := by
  rw [F,mul_div_cancel₀ _ S.tp.ne']
  ring

theorem identity :
    S.t * S.fee - S.M - S.B * S.ℓ * (1 - S.t) * S.Γ =
      S.t * (S.basic S.F - (S.eRate S.a - S.base + S.p) * S.M) := by
  rw [S.gamma,fee,basic,δ]
  linear_combination (S.t * S.eRate S.a - 1) * S.M_form + (1 - S.B * S.t * S.F) * S.ℓeq

theorem pricing : S.basic S.F < (S.A₀ + S.p) * S.M := by
  have h₁ := sub_neg.mpr S.upper_fee
  rw [S.identity] at h₁
  have h₂ := sub_neg.mp (neg_of_mul_neg_right h₁ S.tp.le)
  exact h₂.trans_le (mul_le_mul_of_nonneg_right (add_le_add_left S.excess _) S.Mp.le)

theorem necessary {f : ℝ} (hf : f ≤ S.F) : S.charge f < 0 := by
  have he : S.basic f ≤ S.basic S.F := by
    rw [basic,basic]
    have hδ := sub_pos.mpr (lt_trans (by norm_num : (1 : ℝ) < 2) S.δℓ)
    linarith only [mul_nonneg (mul_pos S.Bp hδ).le (sub_nonneg.mpr hf)]
  have hp := (div_lt_div_iff_of_pos_right S.Bp).mpr (he.trans_lt S.pricing)
  have hn := mul_lt_mul_of_pos_left S.m_bound S.pp
  rw [show S.p * (S.m * S.t * S.V * (1 + S.p) / (S.p * (1 + S.B * S.p))) =
    S.m * S.t * S.V * (1 + S.p) / (1 + S.B * S.p) by
      rw [← mul_div_assoc,mul_div_mul_left _ _ S.pp.ne']] at hn
  rw [charge]
  rw [mul_div_assoc] at hp
  linarith only [hp,hn]

end Site

end
end SPR.N9.Billing

