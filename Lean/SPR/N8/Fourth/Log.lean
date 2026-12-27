import SPR.N8.Middle.Width

/-!
# The logarithmic derivative of t times a cubic width

The paired square bounds the second derivative even if the cubic
coefficient vanishes. Both orientations have degree at most three.
-/

namespace SPR.N8.Fourth

open Polynomial

noncomputable section

open Middle Set

def g (E : ℝ[X]) (t : ℝ) := slope E t + 1/t

variable {E : ℝ[X]} (h : Width E) (d : E.natDegree ≤ 3)

include h in
theorem pos {t : ℝ} (ht : 0 < t) : 0 < g E t :=
  add_pos_of_nonneg_of_pos (h.slope_nonneg ht) (one_div_pos.mpr ht)

include h d

theorem cap {t : ℝ} (ht : 0 < t) : g E t ≤ 4 / t := by
  have hd := E.natDegree_derivative_le
  have hp := h.pos t ht
  unfold g Middle.slope
  field_simp
  rw [eval_eq_sum_range' (show E.derivative.natDegree < 3 by omega),
    eval_eq_sum_range' (show E.natDegree < 4 by omega)]
  norm_num [Finset.sum_range_succ,coeff_derivative]
  linarith only [h.coeff 0,mul_nonneg (h.coeff 1) ht.le,mul_nonneg (h.coeff 2) (sq_nonneg t)]

private theorem derivative {t : ℝ} (ht : 0 < t) :
    t * E.derivative.derivative.eval t ≤ 2 * E.derivative.eval t := by
  have hd' := E.natDegree_derivative_le
  have hd'' := E.derivative.natDegree_derivative_le
  rw [eval_eq_sum_range' (show E.derivative.derivative.natDegree < 2 by omega),
    eval_eq_sum_range' (show E.derivative.natDegree < 3 by omega)]
  norm_num [Finset.sum_range_succ,coeff_derivative]
  linarith only [h.coeff 1,mul_nonneg (h.coeff 2) ht.le]

private theorem decreases {t : ℝ} (ht : 0 < t) :
    ∃ m : ℝ, m ≤ 0 ∧ HasDerivAt (g E) m t := by
  have hp := h.pos t ht
  have hd := ((E.derivative.hasDerivAt t).div (E.hasDerivAt t) hp.ne').add
    ((hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_id' t) ht.ne')
  refine ⟨_,?_,hd⟩
  have hc := mul_le_mul_of_nonneg_right (derivative h d ht) (mul_pos ht hp).le
  have hs := sq_nonneg (t*E.derivative.eval t-E.eval t)
  field_simp
  linarith only [hc,hs]

/-- A comparison on the positive ray, independent of the width coefficients. -/
theorem anti : AntitoneOn (g E) (Ioi 0) := by
  have hd : DifferentiableOn ℝ (g E) (Ioi 0) := by
    intro t ht
    obtain ⟨_,_,hm⟩ := decreases h d ht
    exact hm.differentiableAt.differentiableWithinAt
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _) hd.continuousOn (hd.mono interior_subset)
  intro t ht
  obtain ⟨m,hm,he⟩ := decreases h d (show 0 < t from interior_subset ht)
  rw [he.deriv]
  exact hm

end
end SPR.N8.Fourth
