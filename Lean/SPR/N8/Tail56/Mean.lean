import SPR.N8.Five.Slack

/-!
# The average exponent of the cubic odd width
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

open Five Middle

def mean (D : ℝ[X]) (t : ℝ) := t*D.derivative.eval t/D.eval t

theorem mean_nn {D : ℝ[X]} (w : Width D) (d : D.natDegree ≤ 3)
    {t : ℝ} (ht : 0 < t) : 0 ≤ mean D t :=
  div_nonneg (mul_nonneg ht.le (SPR.N7.cubicWidth_derivative_nonneg d w.coeff ht.le))
    (w.pos _ ht).le

theorem mean_le {D : ℝ[X]} (w : Width D) (d : D.natDegree ≤ 3)
    {t : ℝ} (ht : 0 < t) : mean D t ≤ 3 := by
  rw [mean,div_le_iff₀ (w.pos _ ht)]
  exact sub_nonneg.mp (Slack.nn w d ht)

theorem mean_mono {D : ℝ[X]} (w : Width D) (d : D.natDegree ≤ 3)
    {u v : ℝ} (hu : 0 < u) (hv : u < v) : mean D u ≤ mean D v := by
  have hp := hu.trans hv
  rw [mean,mean,div_le_div_iff₀ (w.pos _ hu) (w.pos _ hp)]
  simp only [SPR.N7.eval_width_degree_three d,SPR.N7.eval_cubicWidth_derivative d]
  have := w.coeff 0
  have := w.coeff 1
  have := w.coeff 2
  have := w.coeff 3
  have := sub_pos.mpr hv
  linarith only [show 0 ≤ D.coeff 0*D.coeff 1*(v-u) by positivity,
    show 0 ≤ D.coeff 0*D.coeff 2*(v-u)*(v+u) by positivity,
    show 0 ≤ D.coeff 0*D.coeff 3*(v-u)*(v^2+u*v+u^2) by positivity,
    show 0 ≤ D.coeff 1*D.coeff 2*u*v*(v-u) by positivity,
    show 0 ≤ D.coeff 1*D.coeff 3*u*v*(v-u)*(v+u) by positivity,
    show 0 ≤ D.coeff 2*D.coeff 3*u^2*v^2*(v-u) by positivity]

end
end SPR.N8.Tail56
