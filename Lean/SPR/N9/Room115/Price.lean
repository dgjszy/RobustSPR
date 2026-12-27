import SPR.N9.Recover115.Physical

/-!
# Two nonnegative divided differences encode the cost of all three early roots
-/
namespace SPR.N9.Width115.Axis
noncomputable section

open SPR.N8 Polynomial
variable (D : Axis)

def opening := D.γ-D.k-D.gap
def sumGap := D.γ-D.α+(D.δ-D.i)
def before := (D.γ-D.α)*(D.γ-D.i)
def divisor := D.before + (D.δ-D.k)*D.sumGap
def initial := (D.E.eval D.i-D.E.eval D.α)/(D.i-D.α)

theorem sumGap_pos : 0 < D.sumGap :=
  add_pos (sub_pos.mpr (D.ai.trans D.ig)) (sub_pos.mpr D.id')
theorem before_pos : 0 < D.before :=
  mul_pos (sub_pos.mpr (D.ai.trans D.ig)) (sub_pos.mpr D.ig)
theorem divisor_pos : 0 < D.divisor :=
  add_pos D.before_pos (mul_pos (sub_pos.mpr (D.kg.trans D.gd)) D.sumGap_pos)
theorem initial_nonneg : 0 ≤ D.initial :=
  div_nonneg (sub_nonneg.mpr (D.width.mono D.ap.le D.ai.le)) (sub_pos.mpr D.ai).le
theorem price_nonneg : 0 ≤ D.allowance D.k :=
  D.allowance_nonneg (D.ap.trans (D.ai.trans D.ik)).le

theorem initial_eq :
    D.initial = D.g*(D.rest*D.sumGap-D.gap*D.before) := by
  rw [initial,div_eq_iff (sub_pos.mpr D.ai).ne',D.first_diff]
  unfold rest sumGap before
  ring

theorem price_eq :
    D.allowance D.k = D.g*(D.opening*(D.δ-D.k)-D.rest) := by
  rw [← D.account_all,surplus,opening,sub_self,zero_mul,mul_zero,sub_zero]

end
end SPR.N9.Width115.Axis
