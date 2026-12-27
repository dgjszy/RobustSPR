import SPR.N9.Center.Early

/-!
# Additional gain from a preceding contact in cell zero

The same odd width is evaluated at both contacts in cell three.
Its contribution is strictly larger than that of the lower odd axis.
-/

namespace SPR.N9.Center

open Polynomial SPR.General SPR.General.Loss Bands Ratio

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {R : Realization K b d}
  {m : Bool} (w : Mark R 0 m) (a : Mark R 3 false) (c : Mark R 3 true)
  (u : Mark R 4 false) (v : Mark R 4 true)
  (x : Mark R 5 false) (y : Mark R 5 true)

theorem to_zero :
    step a.x c.x 0 + step a.x c.x x.x + step a.x c.x y.x + step a.x c.x v.x +
      2 * step a.x c.x u.x + 2 * step a.x c.x w.x <
    growth a.x c.x (face K b false false false) := by
  have h := a.pair c
  have hs := R.ref.stable
  have hd := R.degree8
  have he := a.neighbor_growth c true false true (by decide) (by decide)
  change growth a.x c.x (face K b false false false) = _ at he
  have hj := (Windows.one_before R false).trans (a.left 3 (by decide) (by decide))
  have hk := (c.lt u (by decide)).trans (u.before true false 1 (by decide) (by decide))
  have hp := Windows.first_gap hs true hj (h.trans hk)
  have hq := Windows.first_gap hs true (hj.trans h) hk
  have hw := cross R.ref true a.pos c.pos (a.odd_sign true (by decide))
    (c.odd_sign true (by decide)) hq
  rw [edge_growth hs true false hp.ne hq.ne] at hw
  have i₁ := step_left h (w.right 1 (by decide) (by omega)) (a.left 1 (by decide) (by decide))
  have i₂ := step_left h (root_pos hs false false 0)
    (a.after false false 0 (by decide) (by decide))
  have h₄ : root hs false true 3 < root hs false false 3 := band_order hs R.ref false 3
  have i₃ := step_right h (c.lt y (by decide))
    ((y.before false true 3 (by decide) (by decide)).trans h₄)
  have j₁ := step_left h (w.before true false 0 (by decide) (by cases m <;> decide)) hj
  have j₂ := step_right h (c.lt u (by decide))
    (u.before true false 1 (by decide) (by decide))
  have j₃ := step_right h (c.lt x (by decide))
    (x.before true false 2 (by decide) (by decide))
  have h₅ : root hs true true 3 < root hs true false 3 := band_order hs R.ref true 3
  have j₄ := step_right h (c.before true true 3 (by decide) (by decide)) h₅
  linarith only [early a c u v,he,hw,i₁,i₂,i₃,j₁,j₂,j₃,j₄]

end SPR.N9.Center
