import SPR.N9.SixthSlope.Gauge

/-!
# The true sixth contact and the nonnegative odd-width derivative
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

theorem width_rate (e : Bool) :
    0 ≤ (M.D.W e).derivative.eval M.g/(M.D.W e).eval M.g := by
  apply div_nonneg _ (M.positive_width e M.gp.le).le
  rw [eval_eq_sum_range]
  apply Finset.sum_nonneg
  intro i _
  rw [coeff_derivative]
  exact mul_nonneg (mul_nonneg (M.widths e _) (by positivity)) (pow_nonneg M.gp.le _)

def sixth_line (t : ℝ) :=
  M.σ*(t-M.c)*(t-M.d)*(M.j-t)*(M.z-t)*M.Dₒ.eval t

theorem sixth_line_eq (t : ℝ) :
    (M.reduced true).eval t - M.sixth_line t = (M.reduced false).eval t := by
  have he : M.sixth_line t = M.Cw.eval t * ((M.H true).eval t - (M.H false).eval t) := by
    rw [sixth_line,M.weakC,← neg_sub t M.j,← neg_sub t M.z]
    have hh : M.Dₒ.eval t = (M.H true).eval t - (M.H false).eval t := eval_sub _ _ _
    rw [hh]
    simp only [mul_neg,neg_mul,neg_neg]
    simp only [mul_assoc]
  rw [he,reduced,reduced,eval_add,eval_add,eval_mul,eval_mul,eval_mul]
  ring

theorem sixth_line_gauge :
    Gauge M.g M.sixth_line (0+1/(M.g-M.c)+1/(M.g-M.d)+ -(1/(M.j-M.g))+
      -(1/(M.z-M.g)) + M.Dₒ.derivative.eval M.g/M.Dₒ.eval M.g) :=
  (((((Gauge.coeff M.sp).mul (Gauge.left M.cg)).mul (Gauge.left M.dg)).mul
    (Gauge.right M.gj)).mul (Gauge.right M.gz)).mul (Gauge.poly (M.positive_width true M.gp.le))

theorem log_slope {R : ℝ[X]} (h : M.Residual R) :
    2*(1/(M.g-M.v)+1/(M.g-M.f)+ -(1/(M.q-M.g)))+R.derivative.eval M.g/R.eval M.g =
    0+1/(M.g-M.c)+1/(M.g-M.d)+ -(1/(M.j-M.g))+
      -(1/(M.z-M.g)) + M.Dₒ.derivative.eval M.g/M.Dₒ.eval M.g := by
  have he := (((Gauge.left M.vg).mul (Gauge.left M.fg)).mul (Gauge.right M.gq)).sq.mul
    (Gauge.poly (quadratic_pos h M.lowg M.gl))
  have ht (t : ℝ) :
      ((t-M.v)*(t-M.f)*(M.q-t))^2*R.eval t - M.sixth_line t =
        (M.reduced false).eval t := by
    rw [← M.sixth_line_eq,h.at_row,← neg_sub t M.q,mul_neg,neg_sq]
  apply he.agree M.sixth_line_gauge M.gp
  · intro t h₀
    exact sub_nonneg.mp ((ht t).symm ▸ (M.divided false t h₀ : 0 ≤ (M.reduced false).eval t))
  exact sub_eq_zero.mp ((ht M.g).trans M.at_g)

end
end SPR.N9.LastSeven.Face
