import SPR.N9.EndProduct.Credit

/-!
# The affine remainder of the actual quotient at the early interpolation root
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

open Bow

variable {M} {R : ℝ[X]} (h : M.Residual R)
include h

def lin (M : Face) (R : ℝ[X]) := R.coeff 1 + R.coeff 2*(M.a+M.low)

theorem quad_eval (t : ℝ) :
    R.eval t = R.eval M.a + lin M R*(t-M.a) + M.σ*(t-M.a)*(t-M.low) := by
  rw [Bow.expand h.bound.degree t,Bow.expand h.bound.degree M.a,lin,← h.top]
  ring

theorem quad_positive : 0 < R.eval M.a + lin M R*(M.l-M.a) := by
  have hv := M.lowv.trans M.vl
  have h₁ := initial_rate h
  have h₂ := mul_pos (sub_pos.mpr M.alow) h₁
  rw [← chord h.bound.degree (M.alow.trans hv) hv,sub_pos] at h₂
  have hx := sub_pos.mpr (hv.trans M.lq)
  have ht := div_nonneg (h.bound.nonneg M.a M.init) (sub_pos.mpr (M.alow.trans hv)).le
  unfold weighted at h₂
  rw [mul_div_assoc,mul_div_assoc] at h₂
  have h₃ := lt_of_mul_lt_mul_left ((mul_le_mul_of_nonneg_right
    (sub_le_sub_left M.alow.le M.q) ht).trans_lt h₂) hx.le
  rw [div_lt_div_iff₀ (sub_pos.mpr (M.alow.trans hv)) (sub_pos.mpr hv),
    quad_eval h M.low,sub_self,mul_zero,add_zero] at h₃
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr M.alow).le
  linarith only [h₃]

theorem quad_deriv (t : ℝ) :
    R.derivative.eval t = lin M R + M.σ*((t-M.a)+(t-M.low)) := by
  have he : R = C (R.eval M.a) + C (lin M R)*(X-C M.a) +
      C M.σ*(X-C M.a)*(X-C M.low) := by
    apply Polynomial.funext
    intro y
    simpa only [eval_add,eval_mul,eval_C,eval_sub,eval_X] using quad_eval h y
  conv_lhs => rw [he]
  simp [derivative_mul]
  ring

end
end SPR.N9.LastSeven.Face
