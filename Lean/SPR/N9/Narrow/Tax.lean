import SPR.N9.Narrow.Probe

/-!
# Keeping the unpaid part of the low mark exactly
-/

namespace SPR.N9.Billing

noncomputable section

open SplitGain PolePair Normal

namespace Site

variable (S : Site)


def supplement := 2 * S.A₀ * S.t₀ * (1 + S.p) / (3 * (1 + S.B * S.p))
def direct := S.m * S.t₀ * S.V * (1 + S.p) / (1 + S.B * S.p)

theorem paid :
    S.β * S.A₀ * (S.M / S.B) ≤ S.m * S.supplement := by
  have hb := mul_le_mul_of_nonneg_left S.m_bound.le (mul_pos S.βp S.Ap).le
  have ht : S.m * S.t * S.V * (1 + S.p) / (S.p * (1 + S.B * S.p)) ≤
      S.m * S.t₀ * S.V * (1 + S.p) / (S.p * (1 + S.B * S.p)) := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left S.t_lt.le S.mp.le)
        S.Vp.le) (add_pos one_pos S.pp).le) (mul_pos S.pp S.upos).le
  refine (hb.trans (mul_le_mul_of_nonneg_left ht (mul_pos S.βp S.Ap).le)).trans_eq ?_
  rw [β,ratio,supplement]
  have hv := S.Vp
  have hp := S.pp
  have hu := S.upos
  generalize S.B = b, S.p = p, S.V = v at hp hu hv ⊢
  field_simp

theorem still_neg :
    S.basic S.f₀ / S.B - S.tax * (S.M / S.B) - S.direct - S.m * S.supplement < 0 := by
  have hn := S.necessary S.f₀F
  have hd : S.m * S.t * S.V * (1 + S.p) / (1 + S.B * S.p) ≤ S.direct := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left S.t_lt.le S.mp.le)
        S.Vp.le) (add_pos one_pos S.pp).le) S.upos.le
  rw [charge] at hn
  rw [tax]
  linarith only [hn,hd,S.paid]

end Site

end
end SPR.N9.Billing

