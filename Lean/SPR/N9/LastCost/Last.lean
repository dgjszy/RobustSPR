import SPR.N9.LastCost.Signed

/-!
# Logarithmic cost of the two upper rows
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

def priceOf := step M.y M.m

theorem at_high_eq {t : ℝ} (ht : (M.D.Q true true).eval t = 0) :
    M.Xw.eval t*(M.F true).eval t = -(t*M.Cw.eval t*(M.H true).eval t) := by
  rw [Data.Q,eval_add,eval_mul,eval_mul,eval_mul,eval_X] at ht
  exact eq_neg_of_add_eq_zero_left ht

theorem late_pos {t : ℝ} (ht : (M.D.Q true true).eval t = 0)
    (hj : M.j < t) (hl : t < M.l) : 0 < M.upper.eval t := by
  have hp := (M.wp 6 (by decide) (by decide)).trans hj
  rw [M.at_high ht]
  exact neg_pos.mpr (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp (M.cneg hj hl))
    (M.positive_width true hp.le))

theorem at_y : (M.D.Q true true).eval M.y = 0 := M.contact 7
theorem at_m : (M.D.Q true true).eval M.m = 0 := M.contact 8
theorem yp : 0 < M.y := M.pos 7 (by decide)
theorem mp' : 0 < M.m := M.pos 8 (by decide)
theorem yP : 0 < M.upper.eval M.y := M.late_pos M.at_y M.jy M.yl
theorem mP : 0 < M.upper.eval M.m := M.late_pos M.at_m M.jm M.ml

theorem cost :
    growth M.y M.m M.upper ≤ M.priceOf 0 + growth M.y M.m M.Cw + 3*M.priceOf 0 := by
  have hf := (coeff_bounds (M.widths true) M.odd_degree M.yp M.ym
    (M.positive_width true M.yp.le)).2
  norm_num at hf
  have hc := M.cneg M.jy M.yl
  have hd := M.cneg M.jm M.ml
  rw [growth,M.at_high M.at_y,M.at_high M.at_m,change_neg,
    change_mul (mul_ne_zero M.yp.ne' hc.ne) (mul_ne_zero M.mp'.ne' hd.ne)
      (M.positive_width true M.yp.le).ne' (M.positive_width true M.mp'.le).ne',
    change_mul M.yp.ne' M.mp'.ne' hc.ne hd.ne]
  simp only [priceOf,growth,step,sub_zero] at *
  exact add_le_add le_rfl hf

end
end SPR.N9.LastSeven.Face
