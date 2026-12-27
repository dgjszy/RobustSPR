import SPR.N9.Terminal.Corners

/-!
# All sixteen signs at the true axis roots
-/
namespace SPR.N9.Terminal
noncomputable section

open Polynomial Bands Ratio Shift

variable {D : Data}

theorem at_H (h : D.Valid) (u : Bool) (i : Fin 4) :
    Signed ((decide (i.val%2 = 0)) == !u) ((compare D).eval (D.z false u i)) := by
  apply at_axis h false u i
  rw [Bool.not_false,h.hi_eval]
  have ht := ((((weak_sign h false u i 2 (by decide) (by decide) (by decide)).mul
    (weak_sign h false u i 4 (by decide) (by decide) (by decide))).mul
    (weak_sign h false u i 6 (by decide) (by decide) (by decide))).mul
    (weak_sign h false u i 8 (by decide) (by decide) (by decide))).left h.lead
  fin_cases i <;> exact ht

theorem at_F (h : D.Valid) (hl : 0 < (D.P false).coeff 3) (u : Bool) (i : Fin 4) :
    Signed ((decide (i.val%2 = 1)) == !u) ((compare D).eval (D.z true u i)) := by
  apply at_axis h true u i
  rw [Bool.not_true]
  conv => rhs; rw [h.lo_factor]
  simp only [eval_mul,eval_C,eval_sub,eval_X]
  have ht := (((weak_sign h true u i 3 (by decide) (by decide) (by decide)).mul
    (weak_sign h true u i 5 (by decide) (by decide) (by decide))).mul
    (weak_sign h true u i 7 (by decide) (by decide) (by decide))).left hl
  fin_cases i <;> exact ht

end
end SPR.N9.Terminal
