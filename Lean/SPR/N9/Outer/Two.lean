import SPR.N9.Ratio.Axes
import SPR.N9.Ratio.Four

/-!
# The pair 22 before 33

In these coordinates the true readout uses the even width. Monotonicity
suffices, with no upper bound on its growth.
-/

namespace SPR.N9.Outer

open Polynomial SPR.General SPR.General.Loss Bands Ratio

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {R : Realization K b d}
  (x : Mark R 2 false) (y : Mark R 2 true)
  (u : Mark R 3 false) (v : Mark R 3 true)
  (a : Mark R 7 false) (c : Mark R 7 true)

theorem two_edges :
    growth x.x y.x (edge K false true) + step x.x y.x u.x <
      growth x.x y.x (edge K true true) + step x.x y.x (R.w 2) := by
  have h := x.pair y
  have hs := R.ref.stable
  have hd := R.degree8
  have hw := R.weak_after false true 0 (j := 2) (by decide) (by omega) (by
    change (X * SPR.General.RadiusBound.oddAxis b).eval (R.w 2) = 0
    rw [eval_mul,R.w_odd 0 (by omega),mul_zero])
  have h₁ := step_left h hw (x.left 2 (by decide) (by decide))
  have h₂ := step_middle (x.before true true 0 (by decide) (by decide))
    (before_even hs true true (by decide : (0 : Fin 4) < 1))
    (y.after false true 1 (by decide) (by decide))
  have h₃ := step_right h (y.lt u (by decide)) (u.before true true 1 (by decide) (by decide))
  have h₄ := step_right h (y.before false true 2 (by decide) (by decide))
    (before_odd hs true true (le_refl 2))
  have h₅ := step_right h (y.before false true 3 (by decide) (by decide))
    (before_odd hs true true (le_refl 3))
  rw [edge_growth hs false true (x.ne _ _ (by decide)) (y.ne _ _ (by decide)),
    edge_growth hs true true (x.ne _ _ (by decide)) (y.ne _ _ (by decide))]
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem two_lower (ht : d.chart.top = false) :
    step x.x y.x 0 + step x.x y.x u.x + 2 * step x.x y.x v.x + step x.x y.x c.x <
      growth x.x y.x (face K b false false true) := by
  have h := x.pair y
  have hd := R.degree9 ht
  have ha := x.balance y true true (by decide) (by decide)
  have hb := x.neighbor_growth y false true true (by decide) (by decide)
  change growth x.x y.x (face K b false false true) = _ at hb
  have hw := (width_growth R.ref false x.pos h).1
  have h₄ := step_right h (y.lt v (by decide)) (v.right 4 (by decide) (by omega))
  have h₆ := step_right h (y.lt v (by decide)) (v.right 6 (by decide) (by omega))
  have h₈ := step_right h (y.lt c (by decide)) (c.right 8 (by decide) (by omega))
  linarith only [ha,hb,hw,h₄,h₆,h₈,two_edges x y u,x.odd_growth y ht]

include x y u v a c in
theorem no_two (ht : d.chart.top = false) : False := by
  have h := x.pair y
  have hh := (four_cuts R.ref false true u.pos (u.pair v) (v.lt a (by decide)) (a.pair c)
    (u.zero _ _ (by decide) (by decide)) (v.zero _ _ (by decide) (by decide))
    (a.zero _ _ (by decide) (by decide)) (c.zero _ _ (by decide) (by decide))
    x.pos h (x.neighbor_pos false true true (by decide) (by decide))
    (y.neighbor_pos false true true (by decide) (by decide))).2
  have h₀ := step_neg h (y.lt u (by decide))
  have h₁ := step_neg h (y.lt a (by decide))
  have h₂ := step_neg h (y.lt c (by decide))
  linarith only [hh,h₀,h₁,h₂,two_lower x y u v c ht]

end SPR.N9.Outer

