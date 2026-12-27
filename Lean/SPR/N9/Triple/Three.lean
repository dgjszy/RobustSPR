import SPR.N9.Triple.Cubic
import SPR.N9.Triple.Positive
import SPR.N9.Ratio.Signed

/-!
# The falling chord in cell three

The two middle readings use the same upper odd edge. The upper even
edge stays positive while the lower even edge crosses from negative
to positive. This comparison also works when the last weak root is absent.
-/

namespace SPR.N9.Triple

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Ratio

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {R : Realization K b d} {p : Bool}
  (u : Mark R 2 false) (v : Mark R 2 true)
  (x : Mark R 3 false) (y : Mark R 3 true) (w : Mark R 6 p)

include v in
theorem upper_three :
    growth x.x y.x (face K b false true true) <
      growth x.x y.x (block b true) + growth x.x y.x (edge K true true) +
      growth x.x y.x (edge K false true) - growth x.x y.x (edge K false false) := by
  have hx : 0 < (edge K false true).eval x.x := by
    apply middle_pos R.ref.stable
    · exact (v.after false true 1 (by decide) (by decide)).trans (v.lt x (by decide))
    · exact (x.before false false 2 (by decide) (by decide)).trans
        (show root R.ref.stable false false 2 < root R.ref.stable false true 2 from
          band_order R.ref.stable R.ref false 2)
  have hw := rising R.ref false x.pos y.pos (x.even_sign false (by decide))
    (y.even_sign false (by decide)) hx
  have he := x.balance y false true (by decide) (by decide)
  have eq := x.neighbor_growth y false false true (by decide) (by decide)
  change growth x.x y.x (face K b false true true) = _ at eq
  linarith only [hw,he,eq]

theorem three :
    growth x.x y.x (face K b false true true) <
      step x.x y.x 0 + 2 * (step x.x y.x u.x + step x.x y.x v.x + step x.x y.x w.x) := by
  have h := x.pair y
  have hs := R.ref.stable
  have hd := R.degree8
  have bf : root hs false false 2 < root hs false true 2 := band_order hs R.ref false 2
  have lt_y := y.before false false 2 (by decide) (by decide)
  have xv := v.lt x (by decide)
  have f₂ := (v.after false true 1 (by decide) (by decide)).trans xv
  have xf := middle_pos hs false true f₂ ((h.trans lt_y).trans bf)
  have yf := middle_pos hs false true (f₂.trans h) (lt_y.trans bf)
  have he := upper_three v x y
  rw [edge_growth hs false true xf.ne' yf.ne',
    edge_growth hs false false (x.ne _ _ (by decide)) (y.ne _ _ (by decide)),
    edge_growth hs true true (x.ne _ _ (by decide)) (y.ne _ _ (by decide))] at he
  have h₁ := step_left h (u.left 2 (by decide) (by decide)) (u.lt x (by decide))
  have h₂ := step_left h (u.after false true 0 (by decide) (by decide)) (u.lt x (by decide))
  have h₃ := step_left h (v.after true true 0 (by decide) (by decide)) xv
  have h₄ := step_left h (v.after false true 1 (by decide) (by decide)) xv
  have h₅ := step_middle (x.before false false 1 (by decide) (by decide))
    (before_odd hs false true (le_refl 1)) (y.after true true 1 (by decide) (by decide))
  have h₆ := step_right h (y.right 4 (by decide) (by omega))
    (R.weak_before false false 2 (by decide) (by omega) (by decide)
      (by change (X * oddAxis b).eval _ = 0; rw [eval_mul,R.w_odd 1 (by omega),mul_zero]))
  have h₇ := step_right h (lt_y.trans bf) (w.after false true 2 (by decide) (by cases p <;> decide))
  have h₈ := step_right h (y.right 6 (by decide) (by omega)) (w.left 6 (by decide) (by decide))
  have h₉ := step_right h (lt_y.trans (separate hs false false true
    (by decide : (2 : Fin 4) < 3))) (show root hs false true 3 < root hs false false 3 from
      band_order hs R.ref false 3)
  have f₁ := step_pos h (x.after false false 0 (by decide) (by decide))
  have j₃ := step_neg h (y.before true true 2 (by decide) (by decide))
  have j₄ := step_neg h (y.before true true 3 (by decide) (by decide))
  linarith only [he,x.odd_cap y h (by decide),h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,f₁,j₃,j₄]

end SPR.N9.Triple

