import SPR.N8.Twin.Rates

/-!
# An algebraic derivative estimate for cubic widths
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

open Middle

def slack (F : ℝ[X]) (t : ℝ) := 3*F.eval t-t*F.derivative.eval t

namespace Slack

variable {F : ℝ[X]} (w : Width F) (d : F.natDegree ≤ 3) {m p : ℝ}

include d

theorem expand (z : ℝ) : slack F z = 3 * F.coeff 0 + 2 * F.coeff 1 * z + F.coeff 2 * z ^ 2 := by
  rw [slack,SPR.N7.eval_width_degree_three d,SPR.N7.eval_cubicWidth_derivative d]
  ring

include w

theorem nn (hm : 0 < m) : 0 ≤ slack F m := by
  rw [expand d]
  have := w.coeff 0
  have := w.coeff 1
  have := w.coeff 2
  positivity

theorem mono (hm : 0 < m) (hp : m < p) :
    F.eval p * m ^ 3 ≤ F.eval m * p ^ 3 := by
  rw [SPR.N7.eval_width_degree_three d,SPR.N7.eval_width_degree_three d]
  have h := hm.trans hp
  linarith only [mul_nonneg (w.coeff 0) (sub_nonneg.mpr (pow_le_pow_left₀ hm.le hp.le 3)),
    mul_nonneg (mul_nonneg (w.coeff 1) (mul_pos hm h).le)
      (sub_nonneg.mpr (pow_le_pow_left₀ hm.le hp.le 2)),
    mul_nonneg (mul_nonneg (w.coeff 2) (sq_nonneg (m*p))) (sub_pos.mpr hp).le]

theorem compare (hm : 0 < m) (hp : m < p) :
    m * (slack F m * p ^ 3) ≤
      2 * p * (F.eval m * p ^ 3 - F.eval p * m ^ 3) + p * (slack F p * m ^ 3) := by
  rw [expand d,expand d,SPR.N7.eval_width_degree_three d,SPR.N7.eval_width_degree_three d]
  have := w.coeff 0
  have := w.coeff 1
  have := w.coeff 2
  have := hm.trans hp
  have := sub_pos.mpr hp
  linarith only [show 0 ≤ F.coeff 0*p*(p-m)^2*(2*p+m) by positivity,
    show 0 ≤ F.coeff 1*m*p^3*(p-m) by positivity,
    show 0 ≤ F.coeff 2*m^2*p^3*(p-m) by positivity]

end Slack

end
end SPR.N8.Five
