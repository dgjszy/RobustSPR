import SPR.N9.Normal.Data
import SPR.N9.Quintic.Terms

/-!
# Normal factorizations and their two high coefficients

True and weak axes use the same four-factor identities.
-/

namespace SPR.N9.Normal

open Polynomial SPR.General.RadiusBound Bands Ratio

variable {D : Data} {r : ℕ} {up down : Bool} {x y : ℝ}

namespace Data.Valid

open Quintic

variable {p : ℝ[X]} {f : Fin 4 → ℝ}

private theorem coeffs (hs : StrictMono f) (hd : p.natDegree ≤ 4) (hz : ∀ i, p.eval (f i) = 0) :
    Terms p 3 (p.coeff 4) (-(p.coeff 4)*(f 0+f 1+f 2+f 3)) := by
  have he := Shift.factor hs.injective hd hz
  rw [nodeProduct,Fin.prod_univ_four] at he
  have ht := (Terms.four (f 0) (f 1) (f 2) (f 3)).scale (p.coeff 4)
  rw [← he,mul_one,mul_neg,← neg_mul] at ht
  exact ht

private theorem eval_four (hs : StrictMono f) (hd : p.natDegree ≤ 4)
    (hz : ∀ i, p.eval (f i) = 0) (t : ℝ) :
    p.eval t = p.coeff 4 * ((t-f 0)*(t-f 1)*(t-f 2)*(t-f 3)) := by
  have he := congrArg (eval t) (Shift.factor hs.injective hd hz)
  simpa only [eval_mul,eval_C,eval_nodeProduct,Fin.prod_univ_four] using he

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
  eval_four (h.z_order e u) (h.edge e u) (h.root e u) t

theorem edge_terms (e u : Bool) : Terms (D.A e u) 3 ((D.A e u).coeff 4)
    (-((D.A e u).coeff 4)*(D.z e u 0+D.z e u 1+D.z e u 2+D.z e u 3)) :=
  coeffs (h.z_order e u) (h.edge e u) (h.root e u)

theorem w_order (e : Bool) : StrictMono (fun i ↦ D.w (level e i)) := by
  intro i j hij
  apply h.mono
  all_goals unfold level; cases e <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem w_zero (e : Bool) (i : Fin 4) : (D.P e).eval (D.w (level e i)) = 0 := by
  apply h.weak
  all_goals cases e <;> fin_cases i <;> decide

theorem weak_eval (e : Bool) (t : ℝ) :
    (D.P e).eval t = (D.P e).coeff 4 * ((t-D.w (level e 0))*(t-D.w (level e 1))*
      (t-D.w (level e 2))*(t-D.w (level e 3))) :=
  eval_four (h.w_order e) (h.deg e) (h.w_zero e) t

theorem weak_terms (e : Bool) : Terms (D.P e) 3 ((D.P e).coeff 4)
    (-((D.P e).coeff 4)*(D.w (level e 0)+D.w (level e 1)+D.w (level e 2)+D.w (level e 3))) :=
  coeffs (h.w_order e) (h.deg e) (h.w_zero e)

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
end SPR.N9.Normal

