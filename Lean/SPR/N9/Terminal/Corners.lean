import SPR.N9.Terminal.Comparison

/-!
# The true zeros on either axis have forced signs
-/
namespace SPR.N9.Terminal
noncomputable section

open Polynomial Bands Ratio Shift

variable {D : Data}

theorem opposite_end (h : D.Valid) (e u : Bool) (i : Fin 4) :
    Signed (!u) ((D.A e (!u)).eval (D.z e u i)) := by
  have hp := h.pos e _ (h.zpos e u i)
  rw [Data.W,eval_sub] at hp
  cases u
  · rw [h.root e false i,sub_zero] at hp
    exact hp
  · rw [h.root e true i,zero_sub] at hp
    exact neg_pos.mp hp

theorem at_axis (h : D.Valid) (e u : Bool) (i : Fin 4) {s : Bool}
    (hw : Signed s ((D.P (!e)).eval (D.z e u i))) :
    Signed (s == !u) ((compare D).eval (D.z e u i)) := by
  have he := (hw.mul (opposite_end h e u i)).right (opposite_pair h e u i)
  convert he using 1
  cases e <;> cases u <;> simp only [compare,eval_add,eval_mul,Bool.not_false,Bool.not_true,
    h.root] <;> ring

theorem sign_factor {x y : ℝ} {s : Bool} (h : if s then y < x else x < y) :
    Signed s (x-y) := by
  cases s
  · exact sub_neg.mpr h
  · exact sub_pos.mpr h

theorem weak_sign (h : D.Valid) (e u : Bool) (i : Fin 4) (j : ℕ)
    (hj : 2 ≤ j) (hk : j ≤ 8) (he : j%2 = e.toNat) :
    Signed (decide (j < level e i)) (D.z e u i - D.w j) := by
  apply sign_factor
  have hn : level e i ≠ j := by
    cases e <;> simp only [level,Bool.toNat_false,Bool.toNat_true] at he ⊢ <;> omega
  split
  · exact h.before _ _ _ _ hj hk he (by simp_all only [decide_eq_true_eq])
  · exact h.after _ _ _ _ hj hk he (by simp_all only [decide_eq_true_eq]; omega)

end
end SPR.N9.Terminal
