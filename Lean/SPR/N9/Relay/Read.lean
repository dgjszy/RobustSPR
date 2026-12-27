import SPR.N9.Relay.Saturated
import SPR.N9.Relay.Weak

/-!
# One value and one coefficient of the difference of the two spectra
-/

namespace SPR.N9.Relay

noncomputable section


open Polynomial Normal Fall Bands Ratio

namespace Rows

variable (T : Rows)


def widthE := T.D.W false
def widthO := T.D.W true

theorem diff : T.P-T.Q = T.F.X*T.widthE - X*T.F.C*T.widthO := by
  unfold P Q Normal.Data.Q widthE widthO Normal.Data.W Frame.X Frame.C
  ring

theorem constant : T.P.eval 0 - T.Q.eval 0 = T.F.X.eval 0 * T.widthE.eval 0 := by
  rw [← eval_sub,T.diff]
  simp only [eval_mul,eval_sub,eval_X,zero_mul,sub_zero]

theorem order : T.Q.eval 0 ≤ T.P.eval 0 := by
  have hx : 0 < T.F.X.eval 0 := T.ok.start false
  have he : 0 ≤ T.widthE.eval 0 := by rw [← coeff_zero_eq_eval_zero]; exact T.ok.widths false 0
  rw [← sub_nonneg,T.constant]
  exact mul_nonneg hx.le he

theorem first : T.r*T.F.C.eval 0*T.widthO.eval 0 =
    T.r*slope T.Q - T.r*slope T.P - T.rate*(T.P.eval 0-T.Q.eval 0) +
      T.r*T.F.X.eval 0*slope T.widthE := by
  have h := congrArg slope T.diff
  rw [slope_diff,slope_diff,slope_mul,slope_mul,slope_mul,slope_X,eval_mul,eval_X,
    zero_mul,zero_mul,zero_mul,one_mul,add_zero,add_zero] at h
  rw [T.constant]
  linear_combination T.r * h + T.widthE.eval 0 * T.init

theorem slope_bound :
    T.n' - T.m + 2*T.Q.eval 0*(T.cells.lateSum-T.cells.earlySum) +
      (T.P.eval 0-T.Q.eval 0)*(2*T.cells.lateSum-T.rate) ≤ T.r*T.F.C.eval 0*T.widthO.eval 0 := by
  rw [T.first,T.right_fit.first,T.left_fit.first]
  have hx : 0 < T.F.X.eval 0 := T.ok.start false
  have he : 0 ≤ slope T.widthE := by rw [slope_eq]; exact T.ok.widths false 1
  linarith only [mul_nonneg (mul_pos T.rp hx).le he]

theorem second : T.r * T.F.C.eval 0 * T.widthO.eval T.r * T.U =
    T.Q.eval T.r-T.P.eval T.r := by
  have he := congrArg (eval T.r) T.diff
  have hx : T.F.X.eval T.r = 0 := T.ok.weak false 1 (by decide) (by decide) (by decide)
  rw [eval_sub,eval_sub,eval_mul,eval_mul,eval_mul,eval_X,hx,T.odd_at_r] at he
  linarith only [he]

end Rows

end
end SPR.N9.Relay

