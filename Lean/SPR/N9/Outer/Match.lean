import SPR.N9.Outer.Signs

/-!
# Matching distances for the pair 77 with a lower four-contact spectrum

The coefficient three on H minus is essential in this comparison. Two
copies pay for the two middle double contacts. The spare middle roots
are compared with two copies of the second upper odd root.
-/

namespace SPR.N9.Outer

open Polynomial SPR.General SPR.General.Loss Bands Ratio

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {R : Realization K b d}
  (a : Mark R 0 true) (m : Mark R 4 false) (n : Mark R 4 true)
  (x : Mark R 7 false) (y : Mark R 7 true) (l : Mark R 8 false)

theorem match_lower :
    5 * step x.x y.x 0 +
      4 * (step x.x y.x a.x + step x.x y.x m.x + step x.x y.x n.x + step x.x y.x l.x) +
      2 * growth x.x y.x (edge K true true) <
    2 * growth x.x y.x (block b false) + 2 * growth x.x y.x (edge K false false) +
      3 * growth x.x y.x (edge K true false) := by
  have h := x.pair y
  have hs := R.ref.stable
  have hl := y.lt l (by decide)
  have hx := lower_tail x l le_rfl (h.trans hl).le
  have hy := lower_tail x l h.le hl.le
  have xo := x.after true true 2 (by decide) (by decide)
  have xj₃ : root hs true false 2 < x.x :=
    lt_trans (show root hs true false 2 < root hs true true 2 from band_order hs R.ref true 2) xo
  have xj₁ := (root_order hs true false (by decide : (0 : Fin 4) < 2)).trans xj₃
  have xj₂ := (root_order hs true false (by decide : (1 : Fin 4) < 2)).trans xj₃
  have hd := R.degree8
  have h₁ := step_left h (a.right 1 (by decide) (by omega)) (x.left 1 (by decide) (by decide))
  have h₂ := step_left h (a.before true false 0 (by decide) (by decide))
    xj₁
  have h₃ := step_left h (m.before false false 2 (by decide) (by decide))
    (x.after false false 2 (by decide) (by decide))
  have h₄ := step_left h (m.before true false 1 (by decide) (by decide)) xj₂
  have h₅ := step_left h (n.before true false 2 (by decide) (by decide)) xj₃
  have h₆ := step_left h (n.right 5 (by decide) (by omega))
    (x.left 5 (by decide) (by decide))
  have h₇ := step_right h hl (l.before true false 3 (by decide) (by decide))
  have h₈ := step_neg h hl
  have j₁ := step_left h (R.weak_after true true 0 (j := 3) (by decide)
    (by omega) (R.w_even 1 (by omega))) (x.left 3 (by decide) (by decide))
  have j₂ := step_left h
    (show root hs true true 1 < root hs true false 1 from band_order hs R.ref true 1) xj₂
  have j₃ := step_left h (separate hs true true false (by decide : (1 : Fin 4) < 2)) xj₃
  have j₄ := step_left h (R.weak_after true true 2 (j := 7) (by decide)
    (by omega) (R.w_even 3 (by omega))) (x.left 7 (by decide) (by decide))
  have j₅ := step_middle (x.before false false 3 (by decide) (by decide))
    (before_odd hs false true (le_refl 3)) (y.after true true 3 (by decide) (by decide))
  have f₁ := step_left h (root_pos _ _ _ _) (x.after false false 0 (by decide) (by decide))
  have f₂ := step_left h (root_pos _ _ _ _) (x.after false false 1 (by decide) (by decide))
  have f₃ := step_left h (root_pos _ _ _ _) xj₁
  rw [x.even_growth y,
    edge_growth hs false false (x.ne _ _ (by decide)) (y.ne _ _ (by decide)),
    edge_growth hs true true (x.ne _ _ (by decide)) (y.ne _ _ (by decide)),
    edge_growth hs true false hx.ne hy.ne]
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,j₁,j₂,j₃,j₄,j₅,f₁,f₂,f₃]

end SPR.N9.Outer

