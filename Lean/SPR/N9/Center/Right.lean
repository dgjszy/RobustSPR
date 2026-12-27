import SPR.N9.Center.Late

/-!
# Additional bound from a following contact in cell eight

The true lower even axis stays negative at both contacts in cell five.
The upper even endpoint crosses in the decreasing direction.
-/

namespace SPR.N9.Center

open Polynomial SPR.General SPR.General.Loss Bands Ratio

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {R : Realization K b d}
  (a : Mark R 3 false) (c : Mark R 3 true)
  (u : Mark R 4 false) (v : Mark R 4 true)
  (x : Mark R 5 false) (y : Mark R 5 true) {m : Bool} (w : Mark R 8 m)

theorem to_eight (ht : d.chart.top = false) :
    growth x.x y.x (face K b false false false) <
      step x.x y.x 0 + step x.x y.x a.x + step x.x y.x c.x + step x.x y.x u.x +
      2 * step x.x y.x v.x + 2 * step x.x y.x w.x := by
  have h := x.pair y
  have hs := R.ref.stable
  have hd := R.degree9 ht
  have he := x.neighbor_growth y false true false (by decide) (by decide)
  change growth x.x y.x (face K b false false false) = _ at he
  have hj := (v.after false false 2 (by decide) (by decide)).trans (v.lt x (by decide))
  have h₄ : root hs false true 3 < root hs false false 3 := band_order hs R.ref false 3
  have hk := (y.before false true 3 (by decide) (by decide)).trans h₄
  have hp := Windows.last_gap hs false hj (h.trans hk)
  have hq := Windows.last_gap hs false (hj.trans h) hk
  have hw := decline R.ref false x.pos y.pos (x.even_sign true (by decide))
    (y.even_sign true (by decide)) hp
  rw [edge_growth hs false false hp.ne hq.ne] at hw
  have i₁ := step_left h (a.left 2 (by decide) (by decide)) (a.lt x (by decide))
  have i₂ := step_left h (u.left 4 (by decide) (by decide)) (u.lt x (by decide))
  have i₃ := step_right h (y.right 8 (by decide) (by omega))
    (w.left 8 (by decide) (by decide))
  have h₁ : root hs false false 0 < root hs false true 0 := band_order hs R.ref false 0
  have j₁ := step_left h h₁ (x.after false true 0 (by decide) (by decide))
  have j₂ := step_left h (c.after false false 1 (by decide) (by decide)) (c.lt x (by decide))
  have j₃ := step_left h (v.after false false 2 (by decide) (by decide)) (v.lt x (by decide))
  have j₄ := step_right h hk (w.after false false 3 (by decide) (by cases m <;> decide))
  linarith only [late v x y ht,he,hw,i₁,i₂,i₃,j₁,j₂,j₃,j₄]

end SPR.N9.Center
