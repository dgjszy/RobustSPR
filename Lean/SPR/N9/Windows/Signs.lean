import SPR.N9.Windows.Original

/-!
# Where the two purchases take place

In the forward chart the second and third even bands cover opposite
sides of the two weak roots. Reflection uses the corresponding odd bands.
-/

namespace SPR.N9.Windows

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Ratio

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {R : Realization K b d}
  (hs : K.Stable) {x : ℝ}

theorem first_gap (odd : Bool) (hl : root hs odd false 0 < x)
    (hr : x < root hs odd false 1) : (edge K odd false).eval x < 0 := by
  have h₂ := hr.trans (root_order hs odd false (by decide : (1 : Fin 4) < 2))
  have h₃ := h₂.trans (root_order hs odd false (by decide : (2 : Fin 4) < 3))
  rw [root_value hs,Fin.prod_univ_four,mul_assoc _ (x - root hs odd false 2)]
  exact mul_neg_of_pos_of_neg (edge_lead hs odd false)
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr hl) (sub_neg.mpr hr))
      (mul_pos_of_neg_of_neg (sub_neg.mpr h₂) (sub_neg.mpr h₃)))

theorem last_gap (odd : Bool) (hl : root hs odd false 2 < x)
    (hr : x < root hs odd false 3) : (edge K odd false).eval x < 0 := by
  have h₁ := (root_order hs odd false (by decide : (1 : Fin 4) < 2)).trans hl
  have h₀ := (root_order hs odd false (by decide : (0 : Fin 4) < 1)).trans h₁
  rw [root_value hs,Fin.prod_univ_four]
  exact mul_neg_of_pos_of_neg (edge_lead hs odd false)
    (mul_neg_of_pos_of_neg (mul_pos (mul_pos (sub_pos.mpr h₀) (sub_pos.mpr h₁))
      (sub_pos.mpr hl)) (sub_neg.mpr hr))

theorem six_before (R : Realization K b d) (j : Bool) :
    R.w 6 < root R.ref.stable false j 3 := by
  have hd := R.degree8
  apply R.weak_before _ _ _ (by decide) (by omega) (by decide)
  change (X * oddAxis b).eval (R.w 6) = 0
  rw [eval_mul,R.w_odd 2 (by omega),mul_zero]

theorem one_before (R : Realization K b d) (j : Bool) :
    root R.ref.stable true j 0 < R.w 3 := by
  have hd := R.degree8
  exact R.weak_after _ _ _ (by decide) (by omega) (R.w_even 1 (by omega))

theorem buy_even (u : Mark R 3 false) (v : Mark R 4 true) :
    (edge K false false).eval (R.w 3) < 0 ∧ (edge K false false).eval (R.w 5) < 0 := by
  have hd := R.degree8
  have h₁ := R.weak_after false false 0 (j := 2) (by decide) (by omega) (by
    change (X * oddAxis b).eval (R.w 2) = 0
    rw [eval_mul,R.w_odd 0 (by omega),mul_zero])
  exact ⟨first_gap R.ref.stable false
    (h₁.trans (R.w_lt (by decide) (by decide) (by omega)))
    ((u.left 3 (by decide) (by decide)).trans (u.before false false 1 (by decide) (by decide))),
    last_gap R.ref.stable false
    ((v.after false false 2 (by decide) (by decide)).trans (v.right 5 (by decide) (by omega)))
    ((R.w_lt (by decide) (by decide) (by omega)).trans (six_before R false))⟩

theorem buy_odd (u : Mark R 4 false) (v : Mark R 5 true) :
    (edge K true false).eval (R.w 4) < 0 ∧ (edge K true false).eval (R.w 6) < 0 := by
  have hd := R.degree8
  have h₄ := R.weak_before true false 3 (j := 7) (by decide) (by omega) (by decide)
    (R.w_even 3 (by omega))
  exact ⟨first_gap R.ref.stable true
    ((one_before R false).trans (R.w_lt (by decide) (by decide) (by omega)))
    ((u.left 4 (by decide) (by decide)).trans (u.before true false 1 (by decide) (by decide))),
    last_gap R.ref.stable true
    ((v.after true false 2 (by decide) (by decide)).trans (v.right 6 (by decide) (by omega)))
    ((R.w_lt (by decide) (by decide) (by omega)).trans h₄)⟩

end SPR.N9.Windows
