import SPR.N9.Outer.Six
import SPR.N9.Outer.Two
import SPR.N9.Triple.Cubic

/-!
# Quantitative first and last chords

The two inequalities pay one rather than two copies of the nearest
double root. Its missing copy will become the reflected chord gain.
-/

namespace SPR.N9.Mirror

open Polynomial SPR.General SPR.General.Loss Bands Ratio

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {R : Realization K b d} {m : Bool}

private theorem odd_low (u : Mark R 2 false) (v : Mark R 2 true) (w : Mark R 7 m) :
    step u.x v.x 0 + (step u.x v.x (R.w 2) + step u.x v.x (R.w 4) +
      step u.x v.x (R.w 6) + step u.x v.x w.x) ≤ growth u.x v.x (block b true) := by
  have h := u.pair v
  have hv := v.lt w (by decide)
  cases ht : d.chart.top
  · rw [u.odd_growth v ht]
    have hb := step_right h hv (w.right 8 (by decide) (by rw [R.degree9 ht]; decide))
    exact add_le_add le_rfl (add_le_add le_rfl hb.le)
  · rw [u.odd_three v ht]
    exact add_le_add le_rfl (add_le_of_nonpos_right (step_neg h hv).le)

theorem early (u : Mark R 2 false) (v : Mark R 2 true)
    (x : Mark R 3 false) (y : Mark R 3 true) (w : Mark R 7 m) :
    step u.x v.x 0 + step u.x v.x x.x + 2 * step u.x v.x y.x + 2 * step u.x v.x w.x <
      growth u.x v.x (face K b false false true) := by
  have h := u.pair v
  have hd := R.degree8
  have he := u.balance v true true (by decide) (by decide)
  have eq := u.neighbor_growth v false true true (by decide) (by decide)
  change growth u.x v.x (face K b false false true) = _ at eq
  have hw := (width_growth R.ref false u.pos h).1
  have h₄ := step_right h (v.lt y (by decide)) (y.right 4 (by decide) (by omega))
  have h₆ := step_right h (v.lt y (by decide)) (y.right 6 (by decide) (by omega))
  have hn := step_neg h (v.lt w (by decide))
  linarith only [he,eq,hw,h₄,h₆,hn,odd_low u v w,Outer.two_edges u v x]

theorem late (w : Mark R 1 m) (x : Mark R 5 false) (y : Mark R 5 true)
    (u : Mark R 6 false) (v : Mark R 6 true) :
    growth u.x v.x (face K b false true false) <
      3 * step u.x v.x 0 + 2 * step u.x v.x w.x + 2 * step u.x v.x x.x +
      step u.x v.x y.x := by
  have h := u.pair v
  have hw := w.lt u (by decide)
  have ha := step_left h (w.left 1 (by decide) (by decide)) hw
  linarith only [ha,step_pos h hw,Outer.six_upper x y u v]

end SPR.N9.Mirror

