import SPR.N9.Ratio.Axes

/-!
# A spare distance on the first exterior pair

The second copy of the first double zero is reserved for reflection.
Two neighbouring true factors replace the upper even tail estimates.
-/

namespace SPR.N9.Outside

open Polynomial SPR.General SPR.General.Loss Bands Ratio

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {R : Realization K b d}
  (a : Mark R 1 false) (c : Mark R 1 true)
  (u : Mark R 2 false) (v : Mark R 2 true)
  (m : Mark R 4 false) (w : Mark R 6 true)
  (x : Mark R 7 false) (y : Mark R 7 true) (l : Mark R 8 false)

theorem early :
    step a.x c.x 0 + step a.x c.x u.x + 2 * step a.x c.x v.x + 2 * step a.x c.x w.x <
      growth a.x c.x (face K b false true true) := by
  have h := a.pair c
  have hs := R.ref.stable
  have hd := R.degree8
  have h₀ : step a.x c.x 0 ≤ step a.x c.x (R.w 1) := by
    rcases (R.w_nonneg 1).eq_or_lt with he | hp
    · rw [he]
    exact (step_left h hp (a.left 1 (by decide) (by decide))).le
  have h₁ := step_right h (c.lt v (by decide)) (v.right 3 (by decide) (by omega))
  have h₂ := step_right h (c.lt v (by decide)) (v.right 5 (by decide) (by omega))
  have h₃ := step_right h (c.lt w (by decide)) (w.right 7 (by decide) (by omega))
  have h₄ := step_middle (a.before false true 0 (by decide) (by decide))
    (before_odd hs true false (le_refl 0)) (c.after true false 0 (by decide) (by decide))
  have h₅ := step_right h (c.lt u (by decide)) (u.before false true 1 (by decide) (by decide))
  have h₆ := step_right h (c.before true false 1 (by decide) (by decide))
    (before_even hs false true (by decide : (1 : Fin 4) < 2))
  have h₇ := step_right h (c.before true false 2 (by decide) (by decide))
    (before_even hs false true (by decide : (2 : Fin 4) < 3))
  have j₄ := step_neg h (c.before true false 3 (by decide) (by decide))
  have hw := step_neg h (c.lt w (by decide))
  have eq := a.neighbor_growth c true true false (by decide) (by decide)
  change growth a.x c.x (face K b false true true) = _ at eq
  have he := a.balance c true false (by decide) (by decide)
  rw [edge_growth hs true false (a.ne _ _ (by decide)) (c.ne _ _ (by decide)),
    edge_growth hs false true (a.ne _ _ (by decide)) (c.ne _ _ (by decide)),
    a.even_growth c] at he
  linarith only [he,eq,(width_growth R.ref true a.pos h).1,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,j₄,hw]

end SPR.N9.Outside

