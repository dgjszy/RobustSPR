import SPR.N9.Ratio.Axes

/-!
# The exterior pair reads a three-contact spectrum

The free contact may have either orientation. In each direction one
late or early true factor cancels with a neighbouring opposite factor.
-/

namespace SPR.N9.Triple

open Polynomial SPR.General SPR.General.Loss Bands Ratio

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {R : Realization K b d} {p : Bool}

theorem first (a : Mark R 1 false) (c : Mark R 1 true)
    (u : Mark R 2 false) (v : Mark R 2 true) (w : Mark R 6 p) :
    step a.x c.x 0 + 2 * (step a.x c.x u.x + step a.x c.x v.x + step a.x c.x w.x) <
      growth a.x c.x (face K b false true true) := by
  have h := a.pair c
  have hs := R.ref.stable
  have hd := R.degree8
  have h₀ : step a.x c.x 0 ≤ step a.x c.x (R.w 1) := by
    rcases (R.w_nonneg 1).eq_or_lt with he | hp
    · rw [he]
    exact (step_left h hp (a.left 1 (by decide) (by decide))).le
  have h₁ := step_right h (c.lt u (by decide)) (u.right 3 (by decide) (by omega))
  have h₂ := step_right h (c.lt v (by decide)) (v.right 5 (by decide) (by omega))
  have h₃ := step_right h (c.lt w (by decide)) (w.right 7 (by decide) (by omega))
  have h₄ := step_middle (a.before false true 0 (by decide) (by decide))
    (before_odd hs true false (le_refl 0)) (c.after true false 0 (by decide) (by decide))
  have h₅ := step_right h (c.lt u (by decide)) (u.before false true 1 (by decide) (by decide))
  have h₆ := step_right h (c.lt v (by decide)) (v.before false true 2 (by decide) (by decide))
  have h₇ := step_right h (c.before true false 2 (by decide) (by decide))
    (before_even hs false true (by decide : (2 : Fin 4) < 3))
  have j₂ := step_neg h (c.before true false 1 (by decide) (by decide))
  have j₄ := step_neg h (c.before true false 3 (by decide) (by decide))
  have hw := step_neg h (c.lt w (by decide))
  have eq := a.neighbor_growth c true true false (by decide) (by decide)
  change growth a.x c.x (face K b false true true) = _ at eq
  have he := a.balance c true false (by decide) (by decide)
  rw [edge_growth hs true false (a.ne _ _ (by decide)) (c.ne _ _ (by decide)),
    edge_growth hs false true (a.ne _ _ (by decide)) (c.ne _ _ (by decide)),
    a.even_growth c] at he
  linarith only [he,eq,(width_growth R.ref true a.pos h).1,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,j₂,j₄,hw]

theorem last (a : Mark R 2 p) (w : Mark R 6 false) (z : Mark R 6 true)
    (x : Mark R 7 false) (y : Mark R 7 true) (ht : d.chart.top = false) :
    growth x.x y.x (face K b false true true) <
      2 * step x.x y.x 0 + 2 * (step x.x y.x a.x + step x.x y.x w.x + step x.x y.x z.x) := by
  have h := x.pair y
  have hs := R.ref.stable
  have hd := R.degree9 ht
  have h₀ := step_left h a.pos (a.lt x (by decide))
  have h₁ := step_left h (a.left 2 (by decide) (by decide)) (a.lt x (by decide))
  have h₂ := step_left h (w.left 4 (by decide) (by decide)) (w.lt x (by decide))
  have h₃ := step_left h (z.left 6 (by decide) (by decide)) (z.lt x (by decide))
  have h₄ := step_neg h (y.right 8 (by decide) (by omega))
  have h₅ := step_middle (x.before false false 3 (by decide) (by decide))
    (before_odd hs false true (le_refl 3)) (y.after true true 3 (by decide) (by decide))
  have h₆ := step_left h (before_even hs true false (by decide : (0 : Fin 4) < 1))
    (x.after false false 1 (by decide) (by decide))
  have h₇ := step_left h (w.after true true 1 (by decide) (by decide)) (w.lt x (by decide))
  have h₈ := step_left h (z.after true true 2 (by decide) (by decide)) (z.lt x (by decide))
  have f₁ := step_left h (root_pos _ _ _ _) (x.after false false 0 (by decide) (by decide))
  have f₃ := step_left h (root_pos _ _ _ _) (x.after false false 2 (by decide) (by decide))
  have eq := x.neighbor_growth y false false true (by decide) (by decide)
  change growth x.x y.x (face K b false true true) = _ at eq
  have he := x.balance y false true (by decide) (by decide)
  rw [edge_growth hs true true (x.ne _ _ (by decide)) (y.ne _ _ (by decide)),
    edge_growth hs false false (x.ne _ _ (by decide)) (y.ne _ _ (by decide)),
    x.odd_growth y ht] at he
  have hw : growth x.x y.x (width K false) ≤ 4 * step x.x y.x 0 :=
    (width_growth R.ref false x.pos h).2
  linarith only [he,eq,hw,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,f₁,f₃]

end SPR.N9.Triple

