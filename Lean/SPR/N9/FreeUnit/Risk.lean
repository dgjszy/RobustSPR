import SPR.N9.FreeUnit.Window

/-!
# The common risk before and after removing its initial fraction
-/

noncomputable section
namespace SPR.N9.FreeUnit.Chart
open FreePin FreePin.Layout Terminal Terminal.Frame
variable (V : Chart)

def lost := V.a * (1 - V.w) / (V.i * V.w)
def basic := (1 - V.w) * V.Q / V.q

theorem w_div : V.w = V.K / V.Q := (eq_div_iff V.Qp.ne').mpr V.wQ

theorem basic_eq : 1 - V.basic = V.k / V.q := by
  unfold basic
  have := V.qp
  field_simp
  linarith only [V.k_eq,V.q_eq,V.wQ]

theorem basic_lt : V.basic < 1 :=
  sub_pos.mp (V.basic_eq.symm ▸ div_pos V.kp V.qp)

theorem lost_eq : V.lost = V.src.earlyLoss := by
  have := V.pos
  have := sub_pos.mpr V.src.vq
  have := sub_pos.mpr V.src.vk
  have := sub_pos.mpr V.src.zi
  rw [lost,V.w_div]
  unfold a K Q i loc earlyLoss
  field_simp
  ring

theorem risk_margin : 1 - V.risk = (1 - V.basic) * (1 - V.lost) := by
  rw [V.basic_eq,V.lost_eq,k,q,loc,loc,div_div_div_cancel_right₀ V.pos.ne']
  exact V.src.lateRisk_eq

theorem risk_eq : V.risk = (1 - V.w) * (V.Q + V.a / V.w) / (V.i * (1 + V.Q)) := by
  rw [V.w_div]
  have := V.pos
  have := sub_pos.mpr V.src.vq
  have := sub_pos.mpr V.src.vk
  have := sub_pos.mpr V.src.zi
  rw [← V.q_eq]
  have := sub_pos.mpr V.src.zq
  unfold risk lateRisk K Q a i q loc
  field_simp
  unfold unit
  ring

theorem lost_cost :
    V.lost * (1 - V.basic) + V.cost / V.μ < 1 - V.basic := by
  have h := V.debit_one
  unfold debit at h
  linarith only [h,V.risk_margin,le_mul_of_one_le_left V.risk_pos.le V.price_ge]


end SPR.N9.FreeUnit.Chart
end
