import SPR.N9.Earlier.Line
import SPR.N9.TerminalGap.Balance

/-!
# The two original pins of the fourth cell

Remove the first and last cubic factors only on their common open gap.
There the residual is nonnegative and the two values are exactly zero.
-/
namespace SPR.N9.FreePin.Layout
open Polynomial Shift Terminal.Frame Earlier Set Filter Topology SPR.N8
noncomputable section

variable (M : Layout)

def profile := Earlier.fee (M.D.Q true false) (M.D.w 3) (M.D.w 7)

def tariff (t : ℝ) := M.lo * ((M.D.w 5 - t) * (M.D.W false).eval t)

theorem residual {t : ℝ} (hc : M.D.w 3 < t) (hj : t < M.D.w 7) :
    M.profile t - M.tariff t = (M.D.Q false false).eval t /
      ((t - M.D.w 3) * (M.D.w 7 - t)) := by
  have u := sub_pos.mpr hc
  have v := sub_pos.mpr hj
  unfold profile Earlier.fee tariff Data.Q Data.W
  rw [M.ok.lo_factor]
  simp only [lo,
    eval_add,eval_mul,eval_C,eval_sub,eval_X]
  field_simp
  ring

theorem equal_at {b : Bool} (r : Pin M.D 4 b) : M.profile r.t = M.tariff r.t := by
  apply sub_eq_zero.mp
  rw [M.residual (r.left 3 (by decide) (by decide)) (r.right 7 (by decide) (by decide)),
    r.zero false false (by decide) (by decide),zero_div]

theorem contact_at {b : Bool} (r : Pin M.D 4 b) :
    HasDerivAt M.profile
      (M.lo * ((M.D.w 5 - r.t) * (M.D.W false).derivative.eval r.t -
        (M.D.W false).eval r.t)) r.t := by
  have hc := r.left 3 (by decide) (by decide)
  have hj := r.right 7 (by decide) (by decide)
  have hmin : IsLocalMin (M.profile - M.tariff) r.t := by
    filter_upwards [Ioo_mem_nhds hc hj,lt_mem_nhds r.pos] with t ht h
    change M.profile r.t - M.tariff r.t ≤ M.profile t - M.tariff t
    rw [M.equal_at r,sub_self,M.residual ht.1 ht.2]
    exact div_nonneg ((M.ok.sheet false false).nonneg t h.le)
      (mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)).le
  have hd : DifferentiableAt ℝ M.profile r.t := by
    refine ((M.D.Q true false).hasDerivAt r.t).differentiableAt.div
      (d := fun t => (t-M.D.w 3)*(M.D.w 7-t)) ?_
      (mul_pos (sub_pos.mpr hc) (sub_pos.mpr hj)).ne'
    fun_prop
  have hpay := (((hasDerivAt_id' r.t).const_sub (M.D.w 5)).mul
    ((M.D.W false).hasDerivAt r.t)).const_mul M.lo
  have e := hmin.hasDerivAt_eq_zero (hd.hasDerivAt.sub hpay)
  have eq := sub_eq_zero.mp e
  convert hd.hasDerivAt using 1
  rw [eq]
  ring

end
end SPR.N9.FreePin.Layout
