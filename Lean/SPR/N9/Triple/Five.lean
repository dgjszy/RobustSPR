import SPR.N9.Triple.Positive
import SPR.N9.Ratio.Axes
import SPR.N9.Ratio.Signed

/-!
# The rising chord in cell five in the original orientation

The upper odd edge is positive at both readings because the first
cell-six contact precedes its third root. The lower odd edge changes
from positive to negative.
-/

namespace SPR.N9.Triple

open Polynomial SPR.General SPR.General.Loss Bands Ratio

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {R : Realization K b d} {p : Bool}
  (a : Mark R 2 p) (x : Mark R 5 false) (y : Mark R 5 true)
  (w : Mark R 6 false) (z : Mark R 6 true)

include w in
theorem lower_five :
    growth x.x y.x (block b false) + growth x.x y.x (edge K false true) +
      growth x.x y.x (edge K true true) - growth x.x y.x (edge K true false) <
      growth x.x y.x (face K b false true true) := by
  have hy : 0 < (edge K true true).eval y.x := by
    apply middle_pos R.ref.stable
    · exact (show root R.ref.stable true true 1 < root R.ref.stable true false 1 from
        band_order R.ref.stable R.ref true 1).trans (y.after true false 1 (by decide) (by decide))
    · exact (y.lt w (by decide)).trans (w.before true true 2 (by decide) (by decide))
  have hw := falling R.ref true x.pos y.pos (x.odd_sign false (by decide))
    (y.odd_sign false (by decide)) hy
  have he := x.balance y true false (by decide) (by decide)
  have eq := x.neighbor_growth y true true false (by decide) (by decide)
  change growth x.x y.x (face K b false true true) = _ at eq
  linarith only [hw,he,eq]

theorem five :
    2 * step x.x y.x 0 + 2 * (step x.x y.x a.x + step x.x y.x w.x + step x.x y.x z.x) <
      growth x.x y.x (face K b false true true) := by
  have h := x.pair y
  have hs := R.ref.stable
  have hd := R.degree8
  have h₂ : root hs true true 1 < root hs true false 1 := band_order hs R.ref true 1
  have jl := x.after true false 1 (by decide) (by decide)
  have jw := w.before true true 2 (by decide) (by decide)
  have jr := (y.lt w (by decide)).trans jw
  have xf := middle_pos hs true true (h₂.trans jl) (h.trans jr)
  have yf := middle_pos hs true true ((h₂.trans jl).trans h) jr
  have he := lower_five x y w
  rw [edge_growth hs true true xf.ne' yf.ne',
    edge_growth hs false true (x.ne _ _ (by decide)) (y.ne _ _ (by decide)),
    edge_growth hs true false (x.ne _ _ (by decide)) (y.ne _ _ (by decide)),
    x.even_growth y] at he
  have j₁ := step_left h
    (show root hs true false 0 < root hs true true 0 from band_order hs R.ref true 0)
    ((separate hs true true false (by decide : (0 : Fin 4) < 1)).trans jl)
  have j₂ := step_left h (a.before true true 1 (by decide) (by cases p <;> decide)) (h₂.trans jl)
  have r₁ := step_pos h (x.left 1 (by decide) (by decide))
  have r₃ := step_left h (a.right 3 (by decide) (by omega)) (x.left 3 (by decide) (by decide))
  have r₅ := step_left h (R.weak_after true false 1 (j := 5) (by decide) (by omega)
    (R.w_even 2 (by omega))) (x.left 5 (by decide) (by decide))
  have f₁ := step_left h (root_pos _ _ _ _) (x.after false true 0 (by decide) (by decide))
  have f₂ := step_left h (root_pos _ _ _ _) (x.after false true 1 (by decide) (by decide))
  have f₃ := step_middle (x.before false true 2 (by decide) (by decide))
    (before_odd hs true false (le_refl 2)) (y.after true false 2 (by decide) (by decide))
  have yw := y.lt w (by decide)
  have yz := y.lt z (by decide)
  have f₄ := step_right h yw (w.before false true 3 (by decide) (by decide))
  have j₃ := step_right h yw jw
  have j₄ := step_right h yz (z.before true true 3 (by decide) (by decide))
  have r₇ := step_right h yz (z.right 7 (by decide) (by omega))
  have jo := step_neg h (y.before true false 3 (by decide) (by decide))
  linarith only [he,j₁,j₂,r₁,r₃,r₅,f₁,f₂,f₃,f₄,j₃,j₄,r₇,jo]

end SPR.N9.Triple

