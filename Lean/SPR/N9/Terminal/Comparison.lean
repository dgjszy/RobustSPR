import SPR.N9.Shift.Signs

/-!
# One comparison polynomial for all four choices
-/
namespace SPR.N9.Terminal
noncomputable section

open Polynomial Bands Ratio Shift

variable {D : Data}

def compare (D : Data) :=
  D.P false * D.A false false * D.A false true * (D.A true false + D.A true true) +
    D.P true * D.A true false * D.A true true * (D.A false false + D.A false true)

theorem diagonal (D : Data) (e o : Bool) :
    compare D = D.A false (!e) * D.A true (!o) * D.Q e o +
      D.A false e * D.A true o * D.Q (!e) (!o) := by
  cases e <;> cases o <;> simp only [compare,Data.Q,Bool.not_false,Bool.not_true] <;> ring

theorem degree (h : D.Valid) : (compare D).natDegree ≤ 16 := by
  rw [diagonal D false true]
  exact natDegree_add_le_of_le
    (natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_mul_le.trans (Nat.add_le_add (h.deg _ _) (h.deg _ _))) (h.sheet _ _).degree))
    (natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_mul_le.trans (Nat.add_le_add (h.deg _ _) (h.deg _ _))) (h.sheet _ _).degree))

theorem opposite_pair (h : D.Valid) (e u : Bool) (i : Fin 4) :
    0 < (D.A (!e) false).eval (D.z e u i) * (D.A (!e) true).eval (D.z e u i) := by
  have h₀ (j : Fin 4) :
      0 < (D.z e u i - D.z (!e) false j)*(D.z e u i - D.z (!e) true j) := by
    have hn : level e i ≠ level (!e) j := by cases e <;> unfold level <;> simp <;> omega
    rcases hn.lt_or_gt with hk | hk
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (h.bands _ _ _ _ _ _ hk))
        (sub_neg.mpr (h.bands _ _ _ _ _ _ hk))
    · exact mul_pos (sub_pos.mpr (h.bands _ _ _ _ _ _ hk))
        (sub_pos.mpr (h.bands _ _ _ _ _ _ hk))
  rw [h.edge_eval,h.edge_eval]
  exact (mul_pos (mul_pos (h.top (!e) false) (h.top (!e) true))
    (mul_pos (mul_pos (h₀ 0) (h₀ 1)) (mul_pos (h₀ 2) (h₀ 3)))).trans_eq (by ring)

end
end SPR.N9.Terminal
