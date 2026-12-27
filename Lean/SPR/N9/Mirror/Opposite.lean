import SPR.N9.Mirror.Small
import SPR.N9.Triple.Positive
import SPR.N9.Ratio.Signed

/-!
# Two readings in cell four before 5566

This is the reflected direction, calculated with the original true
axes. When the last weak odd root is absent, zero log growth replaces
its negative contribution.
-/

namespace SPR.N9.Mirror

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Ratio

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {R : Realization K b d} {m : Bool}
  (w : Mark R 1 m) (p : Mark R 4 false) (q : Mark R 4 true)
  (x : Mark R 5 false) (y : Mark R 5 true) (u : Mark R 6 false) (v : Mark R 6 true)

private theorem weak_odd :
    step p.x q.x 0 + step p.x q.x w.x +
      step p.x q.x (root R.ref.stable false false 1) +
      step p.x q.x y.x + step p.x q.x (root R.ref.stable false false 3) <
      growth p.x q.x (block b true) := by
  have h := p.pair q
  have hd := R.degree8
  have f₂ := R.weak_after false false 1 (j := 4) (by decide) (by omega)
    (by change (X * oddAxis b).eval _ = 0; rw [eval_mul,R.w_odd 1 (by omega),mul_zero])
  have r₂ := step_left h (w.right 2 (by decide) (by omega)) (p.left 2 (by decide) (by decide))
  have r₄ := step_left h f₂ (p.left 4 (by decide) (by decide))
  have r₆ := step_right h (q.lt y (by decide)) (y.right 6 (by decide) (by omega))
  have h₄ := q.before false false 3 (by decide) (by decide)
  cases ht : d.chart.top
  · have ht' := R.degree9 ht
    have f₄ := R.weak_after false false 3 (j := 8) (by decide) (by omega)
      (by change (X * oddAxis b).eval _ = 0; rw [eval_mul,R.w_odd 3 (by omega),mul_zero])
    linarith only [p.odd_growth q ht,r₂,r₄,r₆,step_right h h₄ f₄]
  linarith only [p.odd_three q ht,r₂,r₄,r₆,step_neg h h₄]

include x in
private theorem rising :
    growth p.x q.x (block b true) + growth p.x q.x (edge K true false) +
      growth p.x q.x (edge K false true) - growth p.x q.x (edge K false false) <
      growth p.x q.x (face K b false true false) := by
  have hp : 0 < (edge K false true).eval q.x := by
    apply Triple.middle_pos R.ref.stable
    · exact (show root R.ref.stable false true 1 < root R.ref.stable false false 1 from
        band_order R.ref.stable R.ref false 1).trans (q.after false false 1 (by decide) (by decide))
    · exact (q.lt x (by decide)).trans (x.before false true 2 (by decide) (by decide))
  have hw := Triple.falling R.ref false p.pos q.pos (p.even_sign false (by decide))
    (q.even_sign false (by decide)) hp
  have he := p.balance q false false (by decide) (by decide)
  have eq := p.neighbor_growth q false false false (by decide) (by decide)
  change growth p.x q.x (face K b false true false) = _ at eq
  linarith only [hw,he,eq]

theorem four_lower :
    step p.x q.x 0 + step p.x q.x u.x + step p.x q.x v.x + step p.x q.x y.x +
      2 * step p.x q.x x.x + 2 * step p.x q.x w.x <
      growth p.x q.x (face K b false true false) := by
  have h := p.pair q
  have hs := R.ref.stable
  have h₂ : root hs false true 1 < root hs false false 1 := band_order hs R.ref false 1
  have h₄ : root hs true true 3 < root hs true false 3 := band_order hs R.ref true 3
  have fp := h₂.trans (p.after false false 1 (by decide) (by decide))
  have fx := x.before false true 2 (by decide) (by decide)
  have fq := (q.lt x (by decide)).trans fx
  have hp := Triple.middle_pos hs false true fp (h.trans fq)
  have hq := Triple.middle_pos hs false true (fp.trans h) fq
  have he := rising p q x
  rw [edge_growth hs false true hp.ne' hq.ne',
    edge_growth hs false false (p.ne _ _ (by decide)) (q.ne _ _ (by decide)),
    edge_growth hs true false (p.ne _ _ (by decide)) (q.ne _ _ (by decide))] at he
  have f₁ := step_left h (show root hs false false 0 < root hs false true 0 from
    band_order hs R.ref false 0)
    ((root_order hs false true (by decide : (0 : Fin 4) < 1)).trans fp)
  have f₂ := step_left h (w.before false true 1 (by decide) (by cases m <;> decide)) fp
  have f₃ := step_right h (q.lt x (by decide)) fx
  have f₄ := step_right h (q.lt u (by decide)) (u.before false true 3 (by decide) (by decide))
  have j₁ := step_pos h (p.after true false 0 (by decide) (by decide))
  have j₂ := step_middle (p.before true false 1 (by decide) (by decide))
    (before_even hs false false (by decide : (1 : Fin 4) < 2))
    (q.after false false 2 (by decide) (by decide))
  have j₃ := step_right h (q.lt x (by decide)) (x.before true false 2 (by decide) (by decide))
  have j₄ := step_right h (q.lt v (by decide))
    ((v.before true true 3 (by decide) (by decide)).trans h₄)
  linarith only [he,f₁,f₂,f₃,f₄,j₁,j₂,j₃,j₄,weak_odd w p q y]

end SPR.N9.Mirror

