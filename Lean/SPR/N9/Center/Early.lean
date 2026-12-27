import SPR.N9.Center.Cross

/-!
# Growth on the pair in cell three

A single lower bound on the weak odd block works in both directions.
The last term of the odd upper edge is kept for a later cancellation.
-/

namespace SPR.N9.Center

open Polynomial SPR.General SPR.General.Loss Bands Ratio

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {R : Realization K b d}
  (a : Mark R 3 false) (c : Mark R 3 true)
  (u : Mark R 4 false) (v : Mark R 4 true)
  (x : Mark R 5 false) (y : Mark R 5 true) {m : Bool}

local notation "s" => step a.x c.x

theorem early :
    s (R.w 1) + s (root R.ref.stable false false 0) + s u.x + s v.x +
      s (root R.ref.stable false false 3) - s (root R.ref.stable true true 3) <
    growth a.x c.x (block b true) := by
  have h := a.pair c
  have hs := R.ref.stable
  have hd := R.degree8
  have he := a.balance c false true (by decide) (by decide)
  rw [edge_growth hs false false (a.ne _ _ (by decide)) (c.ne _ _ (by decide)),
    edge_growth hs true true (a.ne _ _ (by decide)) (c.ne _ _ (by decide)),
    a.even_growth c] at he
  have h₁ := step_left h (Windows.one_before R true) (a.left 3 (by decide) (by decide))
  have h₂ := step_middle (a.before false false 1 (by decide) (by decide))
    (before_odd hs false true (le_refl 1))
    (c.after true true 1 (by decide) (by decide))
  have h₃ := step_right h (c.lt u (by decide)) (u.before false false 2 (by decide) (by decide))
  have h₄ := step_right h (c.lt v (by decide)) (v.right 5 (by decide) (by omega))
  have h₅ := step_right h (c.before true true 2 (by decide) (by decide))
    (R.weak_after true true 2 (j := 7) (by decide) (by omega) (R.w_even 3 (by omega)))
  linarith only [he,h₁,h₂,h₃,h₄,h₅]

theorem from_eight (w : Mark R 8 m) :
    s 0 + s u.x + 2 * s v.x + 2 * s w.x <
      growth a.x c.x (face K b false false false) := by
  have h := a.pair c
  have h₁ : 0 ≤ s (R.w 1) - s 0 := by
    rcases (R.w_nonneg 1).eq_or_lt with hz | hp
    · rw [← hz,sub_self]
    exact sub_nonneg.mpr (step_left h hp (a.left 1 (by decide) (by decide))).le
  have h₂ := step_pos h (a.after false false 0 (by decide) (by decide))
  have h₃ := step_right h (c.lt v (by decide))
    (v.before false false 3 (by decide) (by decide))
  have h₄ := step_neg h (c.before true true 3 (by decide) (by decide))
  have h₅ := step_neg h (c.lt w (by decide))
  have hw := (width_growth R.ref true a.pos h).1
  have eq := a.neighbor_growth c true false true (by decide) (by decide)
  change growth a.x c.x (face K b false false false) = _ at eq
  linarith only [early a c u v,eq,hw,h₁,h₂,h₃,h₄,h₅]

end SPR.N9.Center
