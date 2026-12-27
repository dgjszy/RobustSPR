import SPR.N9.Short.Data
import SPR.N9.Quintic.Terms

/-!
# Four even roots, three odd roots and the true edge products
-/

namespace SPR.N9.Short

open Polynomial SPR.General.RadiusBound Bands Ratio

variable {D : Data} {r : ℕ} {up down : Bool} {x y : ℝ}

namespace Data.Valid

variable (h : D.Valid)
include h

theorem z_order (e u : Bool) : StrictMono (D.z e u) := by
  intro i j hij
  apply h.bands
  unfold level
  omega

theorem upper (e u : Bool) {i j : Fin 4} (hij : i < j) : D.z e u i < D.z e u j :=
  h.z_order e u hij

theorem edge_eval (e u : Bool) (t : ℝ) :
    (D.A e u).eval t = (D.A e u).coeff 4 *
      ((t-D.z e u 0)*(t-D.z e u 1)*(t-D.z e u 2)*(t-D.z e u 3)) :=
  by
    have he := congrArg (eval t)
      (Shift.factor (h.z_order e u).injective (h.edge e u) (h.root e u))
    simpa only [eval_mul,eval_C,eval_nodeProduct,Fin.prod_univ_four] using he

theorem w_order : StrictMono ![D.w 1,D.w 3,D.w 5,D.w 7] :=
  quartet (h.mono 1 3 (by decide) (by decide) (by decide))
    (h.mono 3 5 (by decide) (by decide) (by decide))
    (h.mono 5 7 (by decide) (by decide) (by decide))

theorem w_zero (i : Fin 4) : (D.P false).eval (![D.w 1,D.w 3,D.w 5,D.w 7] i) = 0 := by
  fin_cases i
  · exact h.weak false 1 (by decide) (by decide) (by decide)
  · exact h.weak false 3 (by decide) (by decide) (by decide)
  · exact h.weak false 5 (by decide) (by decide) (by decide)
  exact h.weak false 7 (by decide) (by decide) (by decide)

theorem weak_eval (t : ℝ) :
    (D.P false).eval t = (D.P false).coeff 4 *
      ((t-D.w 1)*(t-D.w 3)*(t-D.w 5)*(t-D.w 7)) := by
  have he := congrArg (eval t) (Shift.factor h.w_order.injective h.hi h.w_zero)
  simpa only [eval_mul,eval_C,eval_nodeProduct,Fin.prod_univ_four] using! he

theorem odd_order : StrictMono ![D.w 2,D.w 4,D.w 6] := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · exact h.mono 2 4 (by decide) (by decide) (by decide)
  exact h.mono 4 6 (by decide) (by decide) (by decide)

theorem odd_zero (i : Fin 3) : (D.P true).eval (![D.w 2,D.w 4,D.w 6] i) = 0 := by
  fin_cases i
  · exact h.weak true 2 (by decide) (by decide) (by decide)
  · exact h.weak true 4 (by decide) (by decide) (by decide)
  exact h.weak true 6 (by decide) (by decide) (by decide)

theorem cubic :
    D.P true = C ((D.P true).coeff 3) * ((X-C (D.w 2))*(X-C (D.w 4))*(X-C (D.w 6))) := by
  have he := Shift.factor h.odd_order.injective h.lo h.odd_zero
  simpa only [nodeProduct,Fin.prod_univ_three] using! he

theorem first (e u : Bool) (h₀ : x < D.z e u 0) : 0 < (D.A e u).eval x := by
  have h₁ := h₀.trans (h.upper e u (by decide : (0 : Fin 4) < 1))
  have h₂ := h₀.trans (h.upper e u (by decide : (0 : Fin 4) < 2))
  have h₃ := h₀.trans (h.upper e u (by decide : (0 : Fin 4) < 3))
  rw [h.edge_eval e u,mul_assoc _ (x-D.z e u 2)]
  exact mul_pos (h.top _ _) (mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr h₀) (sub_neg.mpr h₁))
    (mul_pos_of_neg_of_neg (sub_neg.mpr h₂) (sub_neg.mpr h₃)))

theorem second (e u : Bool) (h₀ : D.z e u 0 < x) (h₁ : x < D.z e u 1) :
    (D.A e u).eval x < 0 := by
  have h₂ := h₁.trans (h.upper e u (by decide : (1 : Fin 4) < 2))
  have h₃ := h₁.trans (h.upper e u (by decide : (1 : Fin 4) < 3))
  rw [h.edge_eval e u,mul_assoc _ (x-D.z e u 2)]
  exact mul_neg_of_pos_of_neg (h.top _ _) (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (sub_pos.mpr h₀) (sub_neg.mpr h₁))
    (mul_pos_of_neg_of_neg (sub_neg.mpr h₂) (sub_neg.mpr h₃)))

theorem third (e u : Bool) (h₁ : D.z e u 1 < x) (h₂ : x < D.z e u 2) :
    0 < (D.A e u).eval x := by
  have h₀ := (h.upper e u (by decide : (0 : Fin 4) < 1)).trans h₁
  have h₃ := h₂.trans (h.upper e u (by decide : (2 : Fin 4) < 3))
  rw [h.edge_eval e u,mul_assoc _ (x-D.z e u 2)]
  exact mul_pos (h.top _ _) (mul_pos (mul_pos (sub_pos.mpr h₀) (sub_pos.mpr h₁))
    (mul_pos_of_neg_of_neg (sub_neg.mpr h₂) (sub_neg.mpr h₃)))

theorem width_mono (e : Bool) (hx : 0 < x) {y : ℝ} (hy : x ≤ y) :
    (D.W e).eval x ≤ (D.W e).eval y := by
  rw [eval_eq_sum_range,eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hx.le hy i) (h.widths e i)


end Data.Valid
end SPR.N9.Short


