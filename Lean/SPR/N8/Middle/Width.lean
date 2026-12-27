import SPR.N8.Orientation.Axes
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Curvature of the actual even width in either orientation

A nonnegative-coefficient polynomial of degree at most four satisfies
t E''(t) ≤ 3 E'(t). Thus E'/E + 3/t is decreasing on the positive
ray. This slightly weaker constant than 9/4 is sufficient for the
spacing argument and includes the true reciprocal quartic width.
-/

namespace SPR.N8

open Polynomial Set SPR.General SPR.General.RadiusBound View

noncomputable section

namespace Middle

/-- A single positive width, allowing vanishing coefficients at either end. -/
structure Width (E : ℝ[X]) : Prop where
  degree : E.natDegree ≤ 4
  coeff : ∀ i, 0 ≤ E.coeff i
  pos : ∀ t, 0 < t → 0 < E.eval t

/-- Ordinary logarithmic derivative on the positive ray. -/
def slope (E : ℝ[X]) (t : ℝ) : ℝ := E.derivative.eval t / E.eval t

namespace Width

variable {E : ℝ[X]} (h : Width E)

include h

theorem mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : E.eval x ≤ E.eval y := by
  rw [eval_eq_sum_range,eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy _) (h.coeff i)

theorem slope_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ slope E t := by
  apply div_nonneg _ (h.pos t ht).le
  rw [eval_eq_sum_range]
  apply Finset.sum_nonneg
  intro i _
  rw [coeff_derivative]
  exact mul_nonneg (mul_nonneg (h.coeff _) (by positivity)) (pow_nonneg ht.le _)

private theorem derivative_le {t : ℝ} (ht : 0 < t) :
    t * E.derivative.derivative.eval t ≤ 3 * E.derivative.eval t := by
  have hd := h.degree
  have hd' := E.natDegree_derivative_le
  have hd'' := E.derivative.natDegree_derivative_le
  rw [eval_eq_sum_range' (show E.derivative.derivative.natDegree < 3 by omega),
    eval_eq_sum_range' (show E.derivative.natDegree < 4 by omega)]
  norm_num [Finset.sum_range_succ,coeff_derivative]
  linarith only [h.coeff 1, mul_nonneg (h.coeff 2) ht.le, mul_nonneg (h.coeff 3) (sq_nonneg t)]

private theorem slope_derivative {t : ℝ} (ht : 0 < t) :
    ∃ m : ℝ, m ≤ 0 ∧ HasDerivAt (fun s ↦ slope E s + 3/s) m t := by
  have hp := h.pos t ht
  have hd := ((E.derivative.hasDerivAt t).div (E.hasDerivAt t) hp.ne').add
    ((hasDerivAt_const t (3 : ℝ)).div (hasDerivAt_id' t) ht.ne')
  refine ⟨_,?_,hd⟩
  have hc := mul_le_mul_of_nonneg_right (h.derivative_le ht) (mul_pos ht hp).le
  have hs := sq_nonneg (2*t*E.derivative.eval t - 3*E.eval t)
  field_simp
  linarith only [hc,hs,sq_nonneg (E.eval t)]

/-- The two tangencies are evaluated against one and the same polynomial. -/
theorem slope_change {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    slope E v - slope E u ≤ 3 * (v-u) / (u*v) := by
  have hd : DifferentiableOn ℝ (fun t ↦ slope E t + 3/t) (Ioi 0) := by
    intro t ht
    obtain ⟨_,_,hm⟩ := h.slope_derivative ht
    exact hm.differentiableAt.differentiableWithinAt
  have ha : AntitoneOn (fun t ↦ slope E t + 3/t) (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _) hd.continuousOn (hd.mono interior_subset)
    intro t ht
    obtain ⟨m,hm,he⟩ := h.slope_derivative (show 0 < t from interior_subset ht)
    rw [he.deriv]
    exact hm
  have hv := hu.trans huv
  have hh := ha hu hv huv.le
  rw [show 3*(v-u)/(u*v) = 3/u - 3/v by field_simp]
  linarith only [hh]

end Width
end Middle

theorem View.even_gap (K : Box 8) (d : Bool) :
    E K d true - E K d false = ev d (evenWidth K) := by
  cases d
  · exact evenEnd_gap K
  · simp only [E,ev,↓reduceIte,← reflect_sub,evenEnd_gap]

theorem Witness.even_width {K : Box 8} (W : Witness K) (d : Bool) :
    Middle.Width (ev d (evenWidth K)) := by
  have hd := (evenWidth_degree K).trans (by decide : 3 ≤ 4)
  refine ⟨ev_degree d hd,fun i ↦ ?_,fun t ht ↦ ?_⟩
  · cases d
    · exact (width_coeff_nonneg K _).1
    · simp only [ev,↓reduceIte,coeff_reflect]
      exact (width_coeff_nonneg K _).1
  · cases d
    · exact (parity_widths_pos W.stable W.failed ht).1
    · have hi := inv_pos.mpr ht
      have hh := reflected hd hi
      rw [inv_inv] at hh
      exact hh.trans_gt (mul_pos (pow_pos ht _) (parity_widths_pos W.stable W.failed hi).1)

end
end SPR.N8
