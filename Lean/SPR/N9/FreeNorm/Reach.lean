import SPR.N9.FreeNorm.Gap
import SPR.N9.FreeUnit.Core

/-!
# The rate bound cancels a short length before interval evaluation
-/

noncomputable section
namespace SPR.N9.FreeUnit.Chart
open FreePin FreePin.Layout Terminal Terminal.Frame
variable (V : Chart)

theorem den_left : V.ξ * V.i < V.π + V.f :=
  (mul_lt_of_lt_one_right V.ξp V.io).trans (V.ξπ.trans (lt_add_of_pos_right _ V.fp))

theorem den_right : (1 - V.β / V.i) / 2 * V.i < V.π + V.f := by
  rw [div_mul_eq_mul_div,sub_mul,one_mul,div_mul_cancel₀ _ V.ip.ne']
  linarith only [V.price_roots.2.2.2]

theorem T_risk : V.E + V.a < V.T * (V.Q + V.a / V.w) := by
  have hw : V.w < V.T := mul_lt_of_lt_one_right V.tp V.mo
  rw [mul_add,V.TQ,← mul_div_assoc]
  exact add_lt_add_right ((lt_div_iff₀ V.wp).mpr
    ((mul_comm V.a V.w).trans_lt (mul_lt_mul_of_pos_right hw V.ap))) _

theorem first_tax {t : ℝ} (hd : t ≤ V.π + V.f) :
    (V.ρ + V.f) * t < V.β * V.G :=
  (mul_le_mul_of_nonneg_left hd (add_pos V.ρp V.fp).le).trans_lt V.prod_bound

theorem eta_cap {d : ℝ} (hd : 0 < d) (he : d * V.i ≤ V.π + V.f) :
    (V.η + V.u) * (1 - V.w) * (V.q + V.E + V.a) * d < V.β * V.T * (V.Q + V.a) * V.q := by
  have h := mul_lt_mul_of_pos_right
    ((mul_lt_mul_of_pos_left V.risk_lt (add_pos V.ηp V.up)).trans
      (V.eta_total.trans (lt_add_of_pos_right _ V.fp))) (mul_pos hd V.ip)
  have hh := h.trans (V.first_tax he)
  rw [V.risk_eq,← V.q_eq,G] at hh
  have hq := V.qp
  have hi := V.ip
  have hb := V.βp
  have h₁ := add_pos (add_pos V.qp V.Ep) V.ap
  have h₂ := add_pos V.Qp V.ap
  have hw := V.wp
  have ht := V.T_risk
  have hf := add_pos V.Qp (div_pos V.ap hw)
  apply lt_of_mul_lt_mul_right _ hf.le
  field_simp at hh ht ⊢
  linarith only [hh,mul_lt_mul_of_pos_right ht (mul_pos (mul_pos hb h₂) hq)]

theorem early_cap :
    (V.η + V.u) * (1 - V.w) * (V.q + V.E + V.a) * max V.ξ ((1 - V.β / V.i) / 2) <
      V.β * V.T * (V.Q + V.a) * V.q := by
  apply V.eta_cap (lt_max_of_lt_left V.ξp)
  rw [max_mul_of_nonneg _ _ V.ip.le]
  exact max_le V.den_left.le V.den_right.le


end SPR.N9.FreeUnit.Chart
end
