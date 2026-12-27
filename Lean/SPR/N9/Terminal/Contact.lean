import SPR.N9.Terminal.Corners

/-!
# The comparison sign at any actual pin
-/
namespace SPR.N9.Terminal
noncomputable section

open Polynomial Bands Ratio Shift

variable {D : Data} {r : ℕ} {up : Bool}

private theorem price {u : Bool} {x a b : ℝ} (hx : Signed (!u) x)
    (h : a < b) : 0 < x*(if u then a-b else b-a) := by
  cases u
  · exact mul_pos hx (sub_pos.mpr h)
  · exact mul_pos_of_neg_of_neg hx (sub_neg.mpr h)

theorem strict_other (h : D.Valid) (R : Pin D r up) :
    0 < (D.Q (!(choice false r)) (!(choice true r))).eval R.t := by
  have hp (e : Bool) : 0 < (D.P e).eval R.t *
      ((D.A e (!(choice e r))).eval R.t - (D.A e (choice e r)).eval R.t) := by
    have he := h.pos e R.t R.pos
    rw [Data.W,eval_sub] at he
    have ht := price (R.sign e) (sub_pos.mp he)
    cases hd : choice e r <;> rw [hd] at ht <;> exact ht
  have hz := R.zero _ _ rfl rfl
  simp only [Data.Q,eval_add,eval_mul] at hz ⊢
  linarith only [hp false,hp true,hz]

theorem pin_nonzero (h : D.Valid) (R : Pin D r up) (e : Bool) :
    (D.A e (choice e r)).eval R.t ≠ 0 := by
  have h₀ (j : Fin 4) : R.t - D.z e (choice e r) j ≠ 0 := by
    rcases lt_or_ge (if up then r+1 else r-1) (level e j) with hx | hx
    · exact sub_ne_zero.mpr (R.before e _ j rfl hx).ne
    · exact sub_ne_zero.mpr (R.after e _ j rfl hx).ne'
  rw [h.edge_eval]
  exact mul_ne_zero (h.top _ _).ne' (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (h₀ 0) (h₀ 1)) (h₀ 2)) (h₀ 3))

private theorem both {u v : Bool} {a b x y : ℝ} (hx : Signed (!u) x) (hy : Signed (!v) y)
    (he : x*a+y*b = 0) (ha : a ≠ 0) : Signed (u != v) (a*b) := by
  have h : Signed (!(!u)) (y*(a*b)) := by
    have hc : y*(a*b) = -(x*a^2) := by linarith only [congrArg (fun t => t*a) he]
    rw [hc]
    exact (hx.right (sq_pos_of_ne_zero ha)).neg
  cases u <;> cases v
  · exact neg_of_mul_neg_right h (le_of_lt hy)
  · exact pos_of_mul_neg_right h (le_of_lt hy)
  · exact pos_of_mul_pos_right h (le_of_lt hy)
  · exact neg_of_mul_pos_right h (le_of_lt hy)

theorem contact (h : D.Valid) (R : Pin D r up) :
    Signed (choice false r != choice true r) ((compare D).eval R.t) := by
  have hz := R.zero _ _ rfl rfl
  rw [diagonal D (choice false r) (choice true r),eval_add,eval_mul,hz,mul_zero,zero_add,
    eval_mul,eval_mul]
  rw [Data.Q,eval_add,eval_mul,eval_mul] at hz
  exact (both (R.sign false) (R.sign true) hz (pin_nonzero h R false)).right (strict_other h R)

end
end SPR.N9.Terminal
