import SPR.N9.Shift.Products

/-!
# Signs of a true edge in its root intervals
-/

namespace SPR.N9.Shift.Data.Valid

open Polynomial

variable {D : Data} (h : D.Valid) {x : ℝ}

include h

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

end SPR.N9.Shift.Data.Valid

