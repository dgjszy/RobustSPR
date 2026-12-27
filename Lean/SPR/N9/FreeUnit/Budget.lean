import SPR.N9.FreeUnit.Terminal
import SPR.N9.FreeUnit.Range
import SPR.N9.FreeHead.Shape

/-!
# Using the two debits before relaxing the common window ratio
-/

noncomputable section
namespace SPR.N9.FreeUnit.Chart
open FreePin FreePin.Layout Terminal Terminal.Frame
variable (V : Chart)

def window := V.src.windowFee
def total := V.cost + V.price * V.risk
def debit := V.cost / V.μ + V.price * V.risk
def unpaid := 1 - V.src.shiftLoss

theorem total_pos : 0 < V.total :=
  add_pos V.cost_pos (mul_pos (one_pos.trans_le V.price_ge) V.risk_pos)

theorem debit_lt : V.debit < V.unpaid := V.src.head_price

theorem unpaid_lt : V.unpaid < 1 := sub_lt_self _ V.src.shiftLoss_pos

theorem debit_one : V.debit < 1 := V.debit_lt.trans V.unpaid_lt

theorem window_gt : 1 < V.window := V.src.windowFee_gt
theorem window_mass : V.μ * V.window < 1 := V.src.fifth_sixth.2

theorem window_lt : V.window * V.total < V.unpaid := by
  have h : V.window < 1 / V.μ := (lt_div_iff₀ V.μp).mpr
    ((mul_comm V.window V.μ).trans_lt V.window_mass)
  have h₁ := (mul_lt_mul_of_pos_right h V.cost_pos).trans
    (mul_lt_mul_of_pos_left (lt_mul_of_one_lt_right V.cost_pos V.src.fifthShape_gt)
      (one_div_pos.mpr V.μp))
  have h₂ := mul_lt_mul V.src.fee_p
    (lt_mul_of_one_lt_right (one_pos.trans V.src.windowFee_gt) V.src.secondFee_gt).le
    (one_pos.trans V.src.windowFee_gt) (one_pos.trans (V.src.premium_gt V.src.jp)).le
  have h₃ := mul_lt_mul_of_pos_right h₂ V.src.lateRisk_pos
  unfold window total cost price risk headTerm
  unfold window cost μ headTerm at h₁
  rw [one_div] at h₁
  refine lt_trans ?_ V.src.marked_margin
  rw [div_eq_mul_inv]
  linarith only [h₁,h₃]

theorem shifted : (V.η + V.u) * V.window * V.total < V.η := by
  have h : V.u / (V.η + V.u) < V.src.shiftLoss := by
    rw [u,η,loc,← add_div,div_div_div_cancel_right₀ V.pos.ne']
    exact V.src.shift_paid
  have hx := add_pos V.ηp V.up
  rw [mul_assoc]
  refine (mul_lt_mul_of_pos_left V.window_lt hx).trans ?_
  unfold unpaid
  linarith only [(div_lt_iff₀ hx).mp h]

theorem fifth_cost :
    V.cost * V.a < V.μ * (1 - V.price * V.risk) * (V.D * V.κ) := by
  have he : V.cost * V.src.fifthShape / V.μ + V.price * V.risk < 1 := by
    apply lt_trans _ V.unpaid_lt
    have h := mul_lt_mul V.src.fee_p
      (one_lt_mul_of_lt_of_le V.src.windowFee_gt V.src.secondFee_gt.le).le
      one_pos (one_pos.trans (V.src.premium_gt V.src.jp)).le
    have hh := mul_lt_mul_of_pos_right h V.src.lateRisk_pos
    unfold cost μ price risk headTerm
    refine lt_trans ?_ V.src.marked_margin
    simp only [div_eq_mul_inv]
    linarith only [hh]
  have hl : V.a / (V.D * V.κ) < V.src.fifthShape := by
    rw [V.Dκ,A,← V.fifth,V.dist,a,div_div_div_cancel_right₀ V.pos.ne']
    exact lt_mul_of_one_lt_left
      (div_pos (sub_pos.mpr V.src.iv) (sub_pos.mpr V.src.Kv)) V.src.rawShape_gt
  have hb := (div_lt_iff₀ V.μp).mp (lt_sub_iff_add_lt.mpr he)
  rw [← div_lt_iff₀ (mul_pos V.Dp V.κp),mul_div_assoc,mul_comm V.μ]
  exact (mul_lt_mul_of_pos_left hl V.cost_pos).trans hb


end SPR.N9.FreeUnit.Chart
end
