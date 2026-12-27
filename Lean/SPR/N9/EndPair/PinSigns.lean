import SPR.N9.EndPair.Turn

/-!
# Comparison signs at the actual contacts, without a strictness assumption on sheets
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

private theorem switch_sign {x a b : ℝ} {u : Bool} (hx : Signed (!u) x) (hab : a < b) :
    x * (if u then b else a) < x * (if !u then b else a) := by
  cases u
  · exact mul_lt_mul_of_pos_left hab hx
  exact mul_lt_mul_of_neg_left hab hx

private theorem product_sign {x y f g : ℝ} {u v : Bool}
    (hx : Signed (!u) x) (hy : Signed (!v) y) (hf : f ≠ 0) (he : x*f+y*g = 0) :
    Signed (u != v) (f*g) := by
  have hp : 0 < -(x*y)*(f*g) := by
    have hz := sq_pos_of_ne_zero (mul_ne_zero hx.ne hf)
    calc
      _ < _ := hz
      _ = _ := by linear_combination (x*f) * he
  have hs := (hx.mul hy).neg.of_product hp
  rwa [show ((! ((!u) == (!v))) = (u != v)) by cases u <;> cases v <;> decide] at hs

theorem cross_form (u v : Bool) :
    C.J = C.D.A false u * C.D.A true v * C.D.Q (!u) (!v) +
      C.D.A false (!u) * C.D.A true (!v) * C.D.Q u v := by
  cases u <;> cases v <;> simp only [J,Data.Q,Bool.not_false,Bool.not_true] <;> ring

theorem improvement (e : Bool) (k : Fin 10) (ht : 0 < C.M.t k) :
    let u := choice e ((route C.late).cell k)
    (C.D.P e).eval (C.M.t k) * (C.D.A e u).eval (C.M.t k) <
      (C.D.P e).eval (C.M.t k) * (C.D.A e (!u)).eval (C.M.t k) := by
  have h := switch_sign (C.M.sign k e) (C.gap e ht.le)
  cases he : choice e ((route C.late).cell k) <;> rw [he] at h <;> exact h

theorem nonzero (k : Fin 10) (ht : 0 < C.M.t k) :
    (C.D.A false (choice false ((route C.late).cell k))).eval (C.M.t k) ≠ 0 := by
  have hn := neg_ne_zero.mpr (right_ne_zero_of_mul (C.M.alternating k).ne')
  have he := C.M.rowF k
  have hp := mul_ne_zero hn (C.M.sign k true).ne
  rw [← he] at hp
  split at hp
  · rename_i h
    rw [h]
    exact hp
  rename_i h
  rw [Bool.eq_false_iff.mpr h,D,C.M.low,eval_mul,eval_X]
  exact mul_ne_zero ht.ne' hp

theorem pin_sign (k : Fin 10) (ht : 0 < C.M.t k) :
    Signed (choice false ((route C.late).cell k) != choice true ((route C.late).cell k))
      (C.base.eval (C.x k)) := by
  rw [x,C.turn ht,C.cross_form (choice false ((route C.late).cell k)) (choice true ((route C.late).cell k)),
    eval_add,eval_mul,eval_mul,eval_mul]
  have hz := C.M.contact k
  rw [D,hz,mul_zero,add_zero]
  apply Signed.left _ (pow_pos (inv_pos.mpr ht) _)
  have h := add_lt_add (C.improvement false k ht)
    (mul_lt_mul_of_pos_left (C.improvement true k ht) ht)
  simp only [Data.Q,eval_add,eval_mul,eval_X,mul_assoc] at hz ⊢
  rw [← mul_assoc]
  apply Signed.right _ (hz.symm.trans_lt h)
  apply product_sign (C.M.sign k false) ((C.M.sign k true).left ht) (C.nonzero k ht)
  rw [mul_assoc]
  exact hz

end Chart

end
end SPR.N9.EndPair
