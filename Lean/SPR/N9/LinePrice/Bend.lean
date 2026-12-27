import SPR.N9.LinePrice.Residual
import Mathlib.Analysis.Polynomial.Basic

/-!
# Either sign of the auxiliary leading coefficient

A convex quadratic at a point before a decreasing chord is nonnegative.
For a concave quadratic we will use the two endpoints of a nonnegative chord.
-/
namespace SPR.N9.LinePrice
noncomputable section

open Polynomial SPR.N8.Five

variable {f : ℝ → ℝ} {c x y z : ℝ}

theorem chord (h : Form 2 c f) (x y z : ℝ) :
    (z - y) * f x + (y - x) * f z - (z - x) * f y =
      c * ((y - x) * (z - y) * (z - x)) := by
  obtain ⟨P, hd, rfl, he⟩ := h
  simp only [he, eval_eq_sum_range' (show P.natDegree < 3 by omega), Finset.sum_range_succ]
  ring

theorem before (h : Form 2 c f) (hc : 0 ≤ c) (hxy : x < y) (hyz : y < z)
    (hy : 0 ≤ f y) (hz : f z ≤ 0) : 0 ≤ f x := by
  have e := chord h x y z
  have ha := sub_pos.mpr hxy
  have hb := sub_pos.mpr hyz
  have hd := sub_pos.mpr (hxy.trans hyz)
  apply nonneg_of_mul_nonneg_right _ hb
  linarith only [e, mul_nonpos_of_nonneg_of_nonpos ha.le hz, mul_nonneg hd.le hy,
    mul_nonneg hc (mul_pos (mul_pos ha hb) hd).le]

theorem inside (h : Form 2 c f) (hc : c ≤ 0) (hxy : x < y) (hyz : y < z)
    (hx : 0 ≤ f x) (hz : 0 ≤ f z) : 0 ≤ f y := by
  have e := chord h x y z
  have ha := sub_pos.mpr hxy
  have hb := sub_pos.mpr hyz
  have hd := sub_pos.mpr (hxy.trans hyz)
  apply nonneg_of_mul_nonneg_right _ hd
  linarith only [e, mul_nonneg ha.le hz, mul_nonneg hb.le hx,
    mul_nonpos_of_nonpos_of_nonneg hc (mul_pos (mul_pos ha hb) hd).le]

open Filter

theorem later (h : Form 2 c f) (hc : 0 < c) (x : ℝ) : ∃ v, x < v ∧ 0 < f v := by
  obtain ⟨P, hd, he, hv⟩ := h
  have hn : P.natDegree = 2 :=
    hd.antisymm (le_natDegree_of_ne_zero (he.symm ▸ hc.ne' : P.coeff 2 ≠ 0))
  have hp : 0 < P.leadingCoeff := by rw [leadingCoeff, hn, he]; exact hc
  have hl : 0 < P.degree := by
    rw [degree_eq_natDegree (leadingCoeff_ne_zero.mp hp.ne'), hn]
    norm_num
  exact ((eventually_gt_atTop x).and
    ((P.tendsto_atTop_of_leadingCoeff_nonneg hl hp.le).eventually_gt_atTop 0)).exists.imp
    (fun v h => ⟨h.1, (hv v).symm ▸ h.2⟩)

/-- Use the same chord identity at an explicit far point. -/
theorem earlier (h : Form 2 c f) (hc : c < 0) (x : ℝ) : ∃ v, v < x ∧ f v < 0 := by
  let m := (|f x| + |f (x + 1) - f x| + 1) / (-c) + 1
  have hq : 0 < (|f x| + |f (x + 1) - f x| + 1) / (-c) := by
    have := neg_pos.mpr hc
    positivity
  have hm : 1 < m := lt_add_of_pos_left _ hq
  have hp : 0 < m := zero_lt_one.trans hm
  have he : m * (-c) = |f x| + |f (x + 1) - f x| + 1 - c := by
    rw [show m = _ + 1 from rfl, add_mul, div_mul_cancel₀ _ (neg_ne_zero.mpr hc.ne)]
    ring
  refine ⟨x - m, sub_lt_self _ hp, ?_⟩
  have e := chord h (x - m) x (x + 1)
  rw [show x + 1 - x = 1 by ring, show x - (x - m) = m by ring,
    show x + 1 - (x - m) = m + 1 by ring] at e
  linarith only [e, congrArg (fun t => t * m) he, mul_le_mul_of_nonneg_left
    (neg_le_abs (f (x + 1) - f x)) hp.le, le_abs_self (f x),
    mul_le_mul_of_nonneg_right hm.le (abs_nonneg (f x)), mul_neg_of_neg_of_pos hc hp, hp]

end
end SPR.N9.LinePrice
