import SPR.N9.Relay.Budget
import SPR.N9.Relay.Axis

/-!
# The two root products in the original box
-/

namespace SPR.N9.Relay

noncomputable section


open Polynomial Normal Fall Bands Ratio

namespace Rows

variable (T : Rows)


open SPR.General.RadiusBound

theorem weak (e : Bool) :
    T.D.P e = C ((T.D.P e).coeff 4) * quad (T.D.w (level e 0)) (T.D.w (level e 1))
      (T.D.w (level e 2)) (T.D.w (level e 3)) := by
  have hh := Shift.factor (T.ok.w_order e).injective (T.ok.deg e) (T.ok.w_zero e)
  simpa only [quad,nodeProduct,Fin.prod_univ_four] using hh

theorem init : T.r * slope T.F.X = -T.F.X.eval 0 * T.rate := by
  have hv : T.F.X = C (T.F.X.coeff 4)*quad T.r T.s T.h T.l := T.weak false
  have he : S (T.r/T.l) (T.r/T.h) (T.r/T.s) (T.r/T.r) = T.rate := by
    rw [div_self T.rp.ne',rate,S]
    ring
  have hh := quad_slope T.rp T.sp T.hp T.lp' T.r
  rw [he] at hh
  rw [hv,slope_mul,eval_mul,eval_C,quad_zero,slope_eq,coeff_C_succ,zero_mul,zero_add]
  linear_combination T.F.X.coeff 4 * hh

theorem odd_at_r : T.F.C.eval T.r = T.F.C.eval 0 * T.U := by
  have hv : T.F.C = C (T.F.C.coeff 4)*quad T.c T.d T.j T.z := T.weak true
  rw [hv,eval_mul,eval_mul,eval_C,eval_C,quad_zero,quad_eval T.cp T.dp T.jp' T.zp]
  unfold U V
  ac_rfl

end Rows

end
end SPR.N9.Relay

