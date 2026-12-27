import SPR.N9.Center.Cross

/-!
# Growth on the pair in cell five

Compare the two true edges while retaining the contribution from
the first even root and the eighth weak crossing.
-/

namespace SPR.N9.Center

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Ratio

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {R : Realization K b d}
  (u : Mark R 4 false) (v : Mark R 4 true)
  (x : Mark R 5 false) (y : Mark R 5 true) {m : Bool}

local notation "s" => step x.x y.x

theorem late (ht : d.chart.top = false) :
    growth x.x y.x (block b false) <
      s 0 + s (R.w 2) + s (R.w 4) + s v.x + s (R.w 8) -
        s (root R.ref.stable false true 0) := by
  have h := x.pair y
  have hs := R.ref.stable
  have hd := R.degree9 ht
  have he := x.balance y true false (by decide) (by decide)
  rw [edge_growth hs false true (x.ne _ _ (by decide)) (y.ne _ _ (by decide)),
    edge_growth hs true false (x.ne _ _ (by decide)) (y.ne _ _ (by decide)),
    x.odd_growth y ht] at he
  have h₁ := step_left h (before_even hs false true (by decide : (0 : Fin 4) < 1))
    (x.after false true 1 (by decide) (by decide))
  have h₂ := step_left h (v.after true false 1 (by decide) (by decide))
    (v.lt x (by decide))
  have h₃ := step_middle (x.before false true 2 (by decide) (by decide))
    (before_odd hs true false (le_refl 2)) (y.after true false 2 (by decide) (by decide))
  have h₄ := step_right h (y.right 6 (by decide) (by omega)) (Windows.six_before R true)
  have h₅ := step_neg h (y.before true false 3 (by decide) (by decide))
  linarith only [he,h₁,h₂,h₃,h₄,h₅]

theorem from_zero (w : Mark R 0 m) (ht : d.chart.top = false) :
    growth x.x y.x (face K b false false false) <
      3 * s 0 + 2 * s w.x + 2 * s u.x + s v.x := by
  have h := x.pair y
  have hs := R.ref.stable
  have hd := R.degree9 ht
  have he := x.neighbor_growth y false true false (by decide) (by decide)
  change growth x.x y.x (face K b false false false) = _ at he
  have hw : growth x.x y.x (width K false) ≤ 4 * s 0 :=
    (width_growth R.ref false x.pos h).2
  have ht₀ := step_left h w.pos (w.lt x (by decide))
  have ht₁ := step_left h (root_pos hs false true 0)
    (x.after false true 0 (by decide) (by decide))
  have ht₂ := step_left h (u.left 2 (by decide) (by decide)) (u.lt x (by decide))
  have ht₃ := step_left h (u.left 4 (by decide) (by decide)) (u.lt x (by decide))
  have ht₄ := step_neg h (y.right 8 (by decide) (by omega))
  have ht₅ := step_pos h (w.lt x (by decide))
  linarith only [late v x y ht,he,hw,ht₀,ht₁,ht₂,ht₃,ht₄,ht₅]

end SPR.N9.Center
