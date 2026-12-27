import SPR.N9.Ratio.Axes
import SPR.N9.Ratio.Four

/-!
# Two late contacts exclude the same saturated upper corner

The calculation stays in the original coordinates. The even width really
may be quartic. The factor t in the weak odd channel is counted explicitly.
-/

namespace SPR.N9.Exchange

open Polynomial SPR.General SPR.General.Loss Bands Ratio

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {R : Realization K b d}
  (u : Mark R 2 false) (v : Mark R 2 true)
  (w : Mark R 6 false) (z : Mark R 6 true)
  (x : Mark R 7 false) (y : Mark R 7 true)

/-- The last weak root is to the right of both readings. -/
theorem last_block (ht : d.chart.top = false) :
    growth x.x y.x (block b true) <
      step x.x y.x 0 + step x.x y.x v.x + step x.x y.x w.x + step x.x y.x z.x := by
  have h := x.pair y
  have hd := R.degree9 ht
  have h₁ := step_left h (v.left 2 (by decide) (by decide)) (v.lt x (by decide))
  have h₂ := step_left h (w.left 4 (by decide) (by decide)) (w.lt x (by decide))
  have h₃ := step_left h (z.left 6 (by decide) (by decide)) (z.lt x (by decide))
  have h₄ := step_neg h (y.right 8 (by decide) (by omega))
  rw [x.odd_growth y ht]
  linarith only [h₁,h₂,h₃,h₄]

/-- The first three true even roots each dominate a zero factor. -/
theorem last_edges :
    growth x.x y.x (edge K true true) + 3 * step x.x y.x 0 <
      growth x.x y.x (edge K false false) + step x.x y.x v.x + step x.x y.x w.x +
      step x.x y.x z.x := by
  have h := x.pair y
  have hs := R.ref.stable
  have h₀ := step_middle (x.before false false 3 (by decide) (by decide))
    (before_odd hs false true (le_refl 3)) (y.after true true 3 (by decide) (by decide))
  have h₁ := step_left h (v.after true true 0 (by decide) (by decide)) (v.lt x (by decide))
  have h₂ := step_left h (w.after true true 1 (by decide) (by decide)) (w.lt x (by decide))
  have h₃ := step_left h (z.after true true 2 (by decide) (by decide)) (z.lt x (by decide))
  have f₁ := step_left h (root_pos _ _ _ _) (x.after false false 0 (by decide) (by decide))
  have f₂ := step_left h (root_pos _ _ _ _) (x.after false false 1 (by decide) (by decide))
  have f₃ := step_left h (root_pos _ _ _ _) (x.after false false 2 (by decide) (by decide))
  rw [edge_growth hs true true (x.ne _ _ (by decide)) (y.ne _ _ (by decide)),
    edge_growth hs false false (x.ne _ _ (by decide)) (y.ne _ _ (by decide))]
  linarith only [h₀,h₁,h₂,h₃,f₁,f₂,f₃]

include u v w z x y in
/-- The original pair 77 is incompatible with four contacts 2266. -/
theorem no_last (ht : d.chart.top = false) : False := by
  have h := x.pair y
  have hh := (four_cuts R.ref true true u.pos (u.pair v) (v.lt w (by decide)) (w.pair z)
    (u.zero _ _ (by decide) (by decide)) (v.zero _ _ (by decide) (by decide))
    (w.zero _ _ (by decide) (by decide)) (z.zero _ _ (by decide) (by decide))
    x.pos h (x.neighbor_pos false false true (by decide) (by decide))
    (y.neighbor_pos false false true (by decide) (by decide))).1
  have eq := x.neighbor_growth y false false true (by decide) (by decide)
  change growth x.x y.x (face K b false true true) = _ at eq
  have he := x.balance y false true (by decide) (by decide)
  have hw : growth x.x y.x (width K false) ≤ 4 * step x.x y.x 0 :=
    (width_growth R.ref false x.pos h).2
  have hu := step_left h u.pos (u.lt x (by decide))
  linarith only [hh,eq,he,hw,hu,last_edges v w z x y,last_block v w z x y ht]

end SPR.N9.Exchange

