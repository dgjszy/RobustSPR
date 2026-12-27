import SPR.N9.Span45.Square

/-!
# The upper corner at a root and at the original second contact
-/
namespace SPR.N9.Across45.Layout
noncomputable section

open Polynomial Normal Bands Ratio
variable (L : Layout)

theorem v_reading :
    L.top*L.K.eval L.v = -(L.v*L.T.eval L.v*L.H₁.eval L.v) := by
  have he := L.early₂.balance_row false true (by decide) (by decide)
  simp only [eval_mul,eval_X] at he
  rw [L.KQ,eval_add,L.Qend,zero_add,eval_mul,top]
  rw [mul_comm (L.P.eval L.v),← mul_assoc,div_mul_cancel₀ _ L.Epos.ne',mul_comm]
  exact he

theorem v_Kpos : 0 < L.K.eval L.v := by
  rw [L.KQ,eval_add,L.Qend,zero_add,eval_mul]
  exact mul_pos (L.early₂.sign false) L.Epos


namespace Probe
variable {L} {t : ℝ} (I : L.Probe t)
include I

theorem recover :
    Real.log L.top + step L.v t 0 + growth L.v t L.T + growth L.v t L.H₁ =
    growth L.v t L.K := by
  have hr := congrArg Real.log L.v_reading
  have hn : L.T.eval L.v < 0 := L.early₂.sign true
  have ho : 0 < L.H₁.eval L.v := Inside.upper_v
  rw [Real.log_mul L.top_pos.ne' L.v_Kpos.ne',Real.log_neg_eq_log,
    Real.log_mul (mul_ne_zero L.vpos.ne' hn.ne) ho.ne',
    Real.log_mul L.vpos.ne' hn.ne] at hr
  simp only [growth,changeLog,step,sub_zero,I.contact]
  rw [Real.log_mul (mul_pos I.pos I.teval).ne' I.one.ne',Real.log_mul I.pos.ne' I.teval.ne']
  linarith only [hr]
end Probe

end
end SPR.N9.Across45.Layout
