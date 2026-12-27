import SPR.N9.Ratio.Axes
import SPR.N9.Ratio.Four

/-!
# Two early contacts exclude the saturated upper corner

A direct growth comparison on the original first-cell pair replaces
the two root replacements. It uses only monotonicity of the odd width.
-/

namespace SPR.N9.Exchange

open Polynomial SPR.General SPR.General.Loss Bands Ratio

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {R : Realization K b d}
  (x : Mark R 1 false) (y : Mark R 1 true)
  (u : Mark R 2 false) (v : Mark R 2 true)
  (w : Mark R 6 false) (z : Mark R 6 true)

/-- The four weak even roots each dominate a prescribed factor.
The first one can even be zero. -/
theorem first_block :
    step x.x y.x 0 + step x.x y.x u.x + step x.x y.x v.x + step x.x y.x w.x <
      growth x.x y.x (block b false) := by
  have h := x.pair y
  have hd := R.degree8
  have h₀ : step x.x y.x 0 ≤ step x.x y.x (R.w 1) := by
    rcases (R.w_nonneg 1).eq_or_lt with he | hp
    · rw [he]
    exact (step_left h hp (x.left 1 (by decide) (by decide))).le
  have h₁ := step_right h (y.lt u (by decide)) (u.right 3 (by decide) (by omega))
  have h₂ := step_right h (y.lt v (by decide)) (v.right 5 (by decide) (by omega))
  have h₃ := step_right h (y.lt w (by decide)) (w.right 7 (by decide) (by omega))
  rw [x.even_growth y]
  exact add_lt_add (add_lt_add (add_lt_add_of_le_of_lt h₀ h₁) h₂) h₃

/-- Only the two first true roots lie inside the reading interval.
The even root is the earlier one. -/
theorem first_edges :
    growth x.x y.x (edge K true false) + step x.x y.x u.x + step x.x y.x v.x +
      step x.x y.x w.x < growth x.x y.x (edge K false true) := by
  have h := x.pair y
  have hs := R.ref.stable
  have h₀ := step_middle (x.before false true 0 (by decide) (by decide))
    (before_odd hs true false (le_refl 0)) (y.after true false 0 (by decide) (by decide))
  have h₁ := step_right h (y.lt u (by decide)) (u.before false true 1 (by decide) (by decide))
  have h₂ := step_right h (y.lt v (by decide)) (v.before false true 2 (by decide) (by decide))
  have h₃ := step_right h (y.lt w (by decide)) (w.before false true 3 (by decide) (by decide))
  have j₁ := step_neg h (y.before true false 1 (by decide) (by decide))
  have j₂ := step_neg h (y.before true false 2 (by decide) (by decide))
  have j₃ := step_neg h (y.before true false 3 (by decide) (by decide))
  rw [edge_growth hs true false (x.ne _ _ (by decide)) (y.ne _ _ (by decide)),
    edge_growth hs false true (x.ne _ _ (by decide)) (y.ne _ _ (by decide))]
  linarith only [h₀,h₁,h₂,h₃,j₁,j₂,j₃]

include x y u v w z in
/-- The original pair 11 is incompatible with four contacts 2266. -/
theorem no_first : False := by
  have h := x.pair y
  have hh := (four_cuts R.ref true true u.pos (u.pair v) (v.lt w (by decide)) (w.pair z)
    (u.zero _ _ (by decide) (by decide)) (v.zero _ _ (by decide) (by decide))
    (w.zero _ _ (by decide) (by decide)) (z.zero _ _ (by decide) (by decide))
    x.pos h (x.neighbor_pos true true false (by decide) (by decide))
    (y.neighbor_pos true true false (by decide) (by decide))).2
  have eq := x.neighbor_growth y true true false (by decide) (by decide)
  change growth x.x y.x (face K b false true true) = _ at eq
  have he := x.balance y true false (by decide) (by decide)
  have hw := (width_growth R.ref true x.pos h).1
  have hz := step_neg h (y.lt z (by decide))
  linarith only [hh,eq,he,hw,hz,first_edges x y u v w,first_block x y u v w]

end SPR.N9.Exchange

