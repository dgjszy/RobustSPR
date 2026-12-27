import SPR.N9.Outer.Signs

/-!
# A late comparison using the two physical widths

At the last odd pair the lower edge has growth below the cubic
width. This pays for the upper odd factor not covered by the even
quartic bound.
-/

namespace SPR.N9.Outside

open Polynomial SPR.General SPR.General.Loss Bands Ratio

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {R : Realization K b d}
  (a : Mark R 1 false) (c : Mark R 1 true)
  (u : Mark R 2 false) (v : Mark R 2 true)
  (m : Mark R 4 false) (w : Mark R 6 true)
  (x : Mark R 7 false) (y : Mark R 7 true) (l : Mark R 8 false)

include m l in
theorem late (ht : d.chart.top = false) :
    growth x.x y.x (face K b false true true) <
      step x.x y.x 0 + step x.x y.x a.x + step x.x y.x c.x + step x.x y.x u.x +
        2 * step x.x y.x v.x + 2 * step x.x y.x w.x := by
  have h := x.pair y
  have hs := R.ref.stable
  have hl := y.lt l (by decide)
  have hx := Outer.lower_tail x l le_rfl (h.trans hl).le
  have hy := Outer.lower_tail x l h.le hl.le
  have h₃ : root hs true false 2 < x.x :=
    lt_trans (show root hs true false 2 < root hs true true 2 from band_order hs R.ref true 2)
      (x.after true true 2 (by decide) (by decide))
  have h₂ := (root_order hs true false (by decide : (1 : Fin 4) < 2)).trans h₃
  have h₁ := (root_order hs true false (by decide : (0 : Fin 4) < 2)).trans h₃
  have r₂ := step_left h (u.left 2 (by decide) (by decide)) (u.lt x (by decide))
  have r₄ := step_left h ((m.left 4 (by decide) (by decide)).trans
    (m.before false false 2 (by decide) (by decide)))
    (x.after false false 2 (by decide) (by decide))
  have r₆ := step_left h (w.left 6 (by decide) (by decide)) (w.lt x (by decide))
  have r₈ := step_right h (y.right 8 (by decide) (by rw [R.degree9 ht]; decide))
    ((l.left 8 (by decide) (by decide)).trans (l.before true false 3 (by decide) (by decide)))
  have j₁ := step_left h (v.after true true 0 (by decide) (by decide)) (v.lt x (by decide))
  have j₂ := step_left h
    (show root hs true true 1 < root hs true false 1 from band_order hs R.ref true 1) h₂
  have j₃ := step_left h (w.after true true 2 (by decide) (by decide)) (w.lt x (by decide))
  have j₄ := step_middle (x.before false false 3 (by decide) (by decide))
    (before_odd hs false true (le_refl 3)) (y.after true true 3 (by decide) (by decide))
  have t₁ := step_left h a.pos (a.lt x (by decide))
  have t₂ := step_left h c.pos (c.lt x (by decide))
  have t₃ := step_left h v.pos (v.lt x (by decide))
  have t₄ := step_left h (root_pos _ _ _ _) h₁
  have t₅ := step_left h (root_pos _ _ _ _) h₃
  have t₆ := step_left h (root_pos _ _ _ _) (x.after false false 0 (by decide) (by decide))
  have t₇ := step_left h (root_pos _ _ _ _) (x.after false false 1 (by decide) (by decide))
  have eq := x.neighbor_growth y false false true (by decide) (by decide)
  change growth x.x y.x (face K b false true true) = _ at eq
  have he := x.balance y false true (by decide) (by decide)
  have hj := Outer.lower_growth x y l
  rw [edge_growth hs true false hx.ne hy.ne] at hj
  rw [edge_growth hs true true (x.ne _ _ (by decide)) (y.ne _ _ (by decide)),
    edge_growth hs false false (x.ne _ _ (by decide)) (y.ne _ _ (by decide)),
    x.odd_growth y ht] at he
  have hw : growth x.x y.x (width K false) ≤ 4 * step x.x y.x 0 :=
    (width_growth R.ref false x.pos h).2
  have hd : growth x.x y.x (width K true) ≤ 3 * step x.x y.x 0 :=
    (width_growth R.ref true x.pos h).2
  linarith only [he,eq,hw,hj,hd,r₂,r₄,r₆,r₈,j₁,j₂,j₃,j₄,t₁,t₂,t₃,t₄,t₅,t₆,t₇]

end SPR.N9.Outside

