import SPR.N9.Mirror.Small
import SPR.N9.Triple.Positive
import SPR.N9.Ratio.Signed

/-!
# Two readings in cell four after 2233

All factors of the selected lower even edge and the two opposite
odd edges are compared in the original coordinates.
-/

namespace SPR.N9.Mirror

open Polynomial SPR.General SPR.General.Loss Bands Ratio

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {R : Realization K b d} {m : Bool}
  (u : Mark R 2 false) (v : Mark R 2 true) (x : Mark R 3 false) (y : Mark R 3 true)
  (p : Mark R 4 false) (q : Mark R 4 true) (w : Mark R 7 m)

include y in
private theorem falling :
    growth p.x q.x (face K b false false true) <
      growth p.x q.x (block b false) + growth p.x q.x (edge K false false) +
      growth p.x q.x (edge K true true) - growth p.x q.x (edge K true false) := by
  have hp : 0 < (edge K true true).eval p.x := by
    apply Triple.middle_pos R.ref.stable
    · exact (y.after true true 1 (by decide) (by decide)).trans (y.lt p (by decide))
    · exact (p.before true false 2 (by decide) (by decide)).trans
        (show root R.ref.stable true false 2 < root R.ref.stable true true 2 from
          band_order R.ref.stable R.ref true 2)
  have hw := Triple.rising R.ref true p.pos q.pos (p.odd_sign false (by decide))
    (q.odd_sign false (by decide)) hp
  have he := p.balance q false false (by decide) (by decide)
  have eq := p.neighbor_growth q true false false (by decide) (by decide)
  change growth p.x q.x (face K b false false true) = _ at eq
  linarith only [hw,he,eq]

theorem four_upper :
    growth p.x q.x (face K b false false true) <
      step p.x q.x 0 + step p.x q.x u.x + step p.x q.x v.x + step p.x q.x x.x +
      2 * step p.x q.x y.x + 2 * step p.x q.x w.x := by
  have h := p.pair q
  have hs := R.ref.stable
  have hd := R.degree8
  have h₃ : root hs true false 2 < root hs true true 2 := band_order hs R.ref true 2
  have h₄ : root hs true true 3 < root hs true false 3 := band_order hs R.ref true 3
  have jl := (y.after true true 1 (by decide) (by decide)).trans (y.lt p (by decide))
  have jq := q.before true false 2 (by decide) (by decide)
  have hp := Triple.middle_pos hs true true jl (h.trans (jq.trans h₃))
  have hq := Triple.middle_pos hs true true (jl.trans h) (jq.trans h₃)
  have he := falling y p q
  rw [edge_growth hs true true hp.ne' hq.ne',
    edge_growth hs false false (p.ne _ _ (by decide)) (q.ne _ _ (by decide)),
    edge_growth hs true false (p.ne _ _ (by decide)) (q.ne _ _ (by decide)),
    p.even_growth q] at he
  have f₁ := step_left h (before_odd hs false false (le_refl 0))
    (p.after true false 0 (by decide) (by decide))
  have f₂ := step_left h (y.after false false 1 (by decide) (by decide)) (y.lt p (by decide))
  have f₃ := step_middle (p.before true false 1 (by decide) (by decide))
    (before_even hs false false (by decide : (1 : Fin 4) < 2))
    (q.after false false 2 (by decide) (by decide))
  have f₄ := step_neg h (q.before false false 3 (by decide) (by decide))
  have r₁ := step_left h (u.left 1 (by decide) (by decide)) (u.lt p (by decide))
  have r₃ := step_left h (x.left 3 (by decide) (by decide)) (x.lt p (by decide))
  have r₅ := step_right h (q.right 5 (by decide) (by omega))
    (R.weak_before true false 2 (by decide) (by omega) (by decide) (R.w_even 2 (by omega)))
  have r₇ := step_right h (q.right 7 (by decide) (by omega)) (w.left 7 (by decide) (by decide))
  have j₁ := step_left h (v.after true true 0 (by decide) (by decide)) (v.lt p (by decide))
  have j₂ := step_left h (y.after true true 1 (by decide) (by decide)) (y.lt p (by decide))
  have j₃ := step_right h (jq.trans h₃) ((R.weak_after true true 2 (j := 7)
    (by decide) (by omega) (R.w_even 3 (by omega))).trans (w.left 7 (by decide) (by decide)))
  have j₄ := step_right h (jq.trans (separate hs true false true
    (by decide : (2 : Fin 4) < 3))) h₄
  linarith only [he,f₁,f₂,f₃,f₄,r₁,r₃,r₅,r₇,j₁,j₂,j₃,j₄,step_pos h p.pos]

end SPR.N9.Mirror

