import SPR.N9.Ratio.Axes
import SPR.N9.Ratio.Four

/-!
# The pair 66 after 55

Two early factors cancel by true interlacing. One more pair, at the
right, uses the last weak even root strictly before the last upper odd
root. The same estimate works at the double endpoint.
-/

namespace SPR.N9.Outer

open Polynomial SPR.General SPR.General.Loss Bands Ratio

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {R : Realization K b d}
  (a : Mark R 1 false) (c : Mark R 1 true)
  (u : Mark R 5 false) (v : Mark R 5 true)
  (x : Mark R 6 false) (y : Mark R 6 true)

theorem six_edges :
    growth x.x y.x (edge K false true) + step x.x y.x (R.w 7) <
      growth x.x y.x (edge K true true) + step x.x y.x v.x := by
  have h := x.pair y
  have hs := R.ref.stable
  have h₁ := step_left h (before_odd hs true true (le_refl 0))
    (x.after true true 0 (by decide) (by decide))
  have h₂ := step_left h (before_odd hs true true (le_refl 1))
    (x.after true true 1 (by decide) (by decide))
  have h₃ := step_left h (v.after false true 2 (by decide) (by decide)) (v.lt x (by decide))
  have h₄ := step_middle (x.before true true 2 (by decide) (by decide))
    (before_even hs true true (by decide : (2 : Fin 4) < 3))
    (y.after false true 3 (by decide) (by decide))
  have hd := R.degree8
  have hw := R.weak_before true true 3 (j := 7) (by decide) (by omega) (by decide)
    (R.w_even 3 (by omega))
  have h₅ := step_right h (y.right 7 (by decide) (by omega)) hw
  rw [edge_growth hs false true (x.ne _ _ (by decide)) (y.ne _ _ (by decide)),
    edge_growth hs true true (x.ne _ _ (by decide)) (y.ne _ _ (by decide))]
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem six_upper :
    growth x.x y.x (face K b false true false) <
      step x.x y.x (R.w 1) + 2 * step x.x y.x u.x + step x.x y.x v.x +
      3 * step x.x y.x 0 := by
  have h := x.pair y
  have ha := x.balance y true true (by decide) (by decide)
  have hb := x.neighbor_growth y true true true (by decide) (by decide)
  change growth x.x y.x (face K b false true false) = _ at hb
  have hd : growth x.x y.x (width K true) ≤ 3 * step x.x y.x 0 :=
    (width_growth R.ref true x.pos h).2
  have h₃ := step_left h (u.left 3 (by decide) (by decide)) (u.lt x (by decide))
  have h₅ := step_left h (u.left 5 (by decide) (by decide)) (u.lt x (by decide))
  linarith only [ha,hb,hd,h₃,h₅,six_edges v x y,x.even_growth y]

include a c u v x y in
theorem no_six : False := by
  have h := x.pair y
  have hh := (four_cuts R.ref true false a.pos (a.pair c) (c.lt u (by decide)) (u.pair v)
    (a.zero _ _ (by decide) (by decide)) (c.zero _ _ (by decide) (by decide))
    (u.zero _ _ (by decide) (by decide)) (v.zero _ _ (by decide) (by decide))
    x.pos h (x.neighbor_pos true true true (by decide) (by decide))
    (y.neighbor_pos true true true (by decide) (by decide))).1
  have h₀ := step_left h a.pos (a.lt x (by decide))
  have h₁ := step_left h (a.left 1 (by decide) (by decide)) (a.lt x (by decide))
  have h₂ := step_left h c.pos (c.lt x (by decide))
  have h₃ := step_pos h (v.lt x (by decide))
  linarith only [hh,h₀,h₁,h₂,h₃,six_upper u v x y]

end SPR.N9.Outer

