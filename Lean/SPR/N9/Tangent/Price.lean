import SPR.N9.Outer.Both
import SPR.N9.Outer.Two
import SPR.N9.Triple.Cubic

/-!
# Two true edges and the third odd pole

A zero initial coefficient and a missing final coefficient are both
essential to the cancellation in the root product estimate.
-/

namespace SPR.N9.Tangent

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Ratio

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {R : Realization K b d}
  (x : Mark R 2 false) (y : Mark R 2 true)
  (u : Mark R 3 false) (v : Mark R 3 true)

theorem price (he : d.chart.zero) (ht : d.chart.top) :
    step x.x y.x u.x + step x.x y.x v.x <
      step x.x y.x (R.w 3) + step x.x y.x (R.w 7) := by
  have hd := R.degree8
  have h := x.pair y
  have hs := R.ref.stable
  have hf₁ := R.weak_after false true 0 (j := 2) (by decide) (by omega) (by
    change (X * oddAxis b).eval (R.w 2) = 0
    rw [eval_mul,R.w_odd 0 (by omega),mul_zero])
  have hf₃ := R.weak_after false true 2 (j := 6) (by decide) (by omega) (by
    change (X * oddAxis b).eval (R.w 6) = 0
    rw [eval_mul,R.w_odd 2 (by omega),mul_zero])
  have ho₃ := R.weak_before true true 2 (j := 5) (by decide) (by omega)
    (by decide) (R.w_even 2 (by omega))
  have h₁ := step_left h hf₁ (x.left 2 (by decide) (by decide))
  have h₂ := step_middle (x.before true true 0 (by decide) (by decide))
    (before_even hs true true (by decide : (0 : Fin 4) < 1))
    (y.after false true 1 (by decide) (by decide))
  have h₃ := step_right h (y.lt u (by decide)) (u.before true true 1 (by decide) (by decide))
  have h₄ := step_right h (y.lt v (by decide)) (v.right 4 (by decide) (by omega))
  have h₅ := step_right h (y.before false true 2 (by decide) (by decide)) hf₃
  have h₆ := step_right h (y.right 5 (by decide) (by omega)) ho₃
  have h₇ := step_right h (y.before false true 3 (by decide) (by decide))
    (before_odd hs true true (le_refl 3))
  have ha := x.balance y true true (by decide) (by decide)
  rw [edge_growth hs false true (x.ne _ _ (by decide)) (y.ne _ _ (by decide)),
    edge_growth hs true true (x.ne _ _ (by decide)) (y.ne _ _ (by decide)),
    x.even_growth y,x.odd_three y ht,Outer.origin R he] at ha
  linarith only [ha,h₁,h₂,h₃,h₄,h₅,h₆,h₇]

end SPR.N9.Tangent
