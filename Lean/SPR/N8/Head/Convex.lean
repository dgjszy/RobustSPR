import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

/-!
# Chord propagation without factoring the quartic

For any cubic N nonnegative at r and g, the function
N(t)/((t-r)(g-t)) on the open interval is an affine function plus
two nonnegative reciprocal terms. Its consecutive divided differences
are ordered. No root of N has to be located, even at the endpoints.
-/

namespace SPR.N8.Head

open Polynomial

noncomputable section

/-- The quotient by the two outside factors. -/
def inner (N : ℝ[X]) (r g t : ℝ) := N.eval t / ((t-r)*(g-t))

variable {N : ℝ[X]} {r g a b x y : ℝ}

private theorem cubic_eval (hd : N.natDegree ≤ 3) (t : ℝ) :
    N.eval t = N.coeff 3 * t^3 + N.coeff 2 * t^2 + N.coeff 1 * t + N.coeff 0 := by
  rw [eval_eq_sum_range' (show N.natDegree < 4 by omega)]
  simp [Finset.sum_range_succ]
  ring

private theorem expansion (hd : N.natDegree ≤ 3) (ha : r < a) (hg : a < g) :
    inner N r g a = -N.coeff 3 * (a+r+g) - N.coeff 2 +
      N.eval r / (g-r) / (a-r) + N.eval g / (g-r) / (g-a) := by
  have h₁ := sub_pos.mpr ha
  have h₂ := sub_pos.mpr hg
  have h₃ := sub_pos.mpr (ha.trans hg)
  unfold inner
  field_simp
  rw [cubic_eval hd a,cubic_eval hd r,cubic_eval hd g]
  ring

private theorem divided (hd : N.natDegree ≤ 3) (hr : r < a) (hab : a < b) (hg : b < g) :
    (inner N r g b - inner N r g a) / (b-a) =
      -N.coeff 3 - N.eval r / (g-r) / ((a-r)*(b-r)) +
      N.eval g / (g-r) / ((g-a)*(g-b)) := by
  rw [expansion hd hr (hab.trans hg),expansion hd (hr.trans hab) hg]
  have h₁ := sub_pos.mpr hr
  have h₂ := sub_pos.mpr hg
  have h₃ := sub_pos.mpr (hr.trans hab)
  have h₄ := sub_pos.mpr (hab.trans hg)
  have h₅ := sub_pos.mpr hab
  generalize N.eval r / (g-r) = m
  generalize N.eval g / (g-r) = n
  field_simp
  ring

private theorem ordered (hd : N.natDegree ≤ 3) (hr : 0 ≤ N.eval r) (hg : 0 ≤ N.eval g)
    (ha : r < a) (hab : a < b) (hbx : b < x) (hx : x < g) :
    (inner N r g b - inner N r g a) / (b-a) ≤
      (inner N r g x - inner N r g b) / (x-b) := by
  have h₁ := sub_pos.mpr ha
  have h₂ := sub_pos.mpr hx
  have h₃ := sub_pos.mpr (ha.trans hab)
  have h₄ := sub_pos.mpr (hbx.trans hx)
  have h₅ := sub_pos.mpr ((ha.trans hab).trans (hbx.trans hx))
  rw [divided hd ha hab (hbx.trans hx),divided hd (ha.trans hab) hbx hx]
  apply add_le_add
  · apply sub_le_sub_left
    apply div_le_div_of_nonneg_left (div_nonneg hr h₅.le) (by positivity)
    exact mul_le_mul (sub_le_sub_right hab.le _) (sub_le_sub_right hbx.le _) h₃.le h₃.le
  · apply div_le_div_of_nonneg_left (div_nonneg hg h₅.le) (by positivity)
    exact mul_le_mul (sub_le_sub_left hab.le _) (sub_le_sub_left hbx.le _) h₂.le
      (sub_nonneg.mpr (hab.trans (hbx.trans hx)).le)

private theorem nonneg_of_div_nonneg_right {a b : ℝ} (h : 0 ≤ a / b) (hb : 0 < b) : 0 ≤ a := by
  simpa only [zero_mul] using (le_div_iff₀ hb).mp h

/-- A nonnegative earlier secant propagates to every later secant. -/
theorem rising (hd : N.natDegree ≤ 3) (hr : 0 ≤ N.eval r) (hg : 0 ≤ N.eval g)
    (ha : r < a) (hab : a < b) (hbx : b ≤ x) (hxy : x < y) (hy : y < g)
    (hna : inner N r g a ≤ 0) (hnb : inner N r g b = 0) :
    0 ≤ inner N r g x ∧ inner N r g x ≤ inner N r g y := by
  have h := div_nonneg (sub_nonneg.mpr (hna.trans hnb.ge)) (sub_nonneg.mpr hab.le)
  have h₁ (t : ℝ) (hbt : b < t) (ht : t < g) : 0 ≤ (inner N r g t - inner N r g b)/(t-b) :=
    h.trans (ordered hd hr hg ha hab hbt ht)
  rcases hbx.eq_or_lt with rfl | hbx'
  · exact ⟨hnb.ge,sub_nonneg.mp (nonneg_of_div_nonneg_right (h₁ y hxy hy) (sub_pos.mpr hxy))⟩
  have h₂ := h₁ x hbx' (hxy.trans hy)
  have h₃ := h₂.trans (ordered hd hr hg (ha.trans hab) hbx' hxy hy)
  exact ⟨hnb.ge.trans (sub_nonneg.mp (nonneg_of_div_nonneg_right h₂ (sub_pos.mpr hbx'))),
    sub_nonneg.mp (nonneg_of_div_nonneg_right h₃ (sub_pos.mpr hxy))⟩

end
end SPR.N8.Head
