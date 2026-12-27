import SPR.N9.Pencil.Rows

/-!
# One positive minimum over exactly the four selected physical positions
-/

namespace SPR.N9.Pencil

noncomputable section

open Split Bands Polynomial
variable {ptn : Pattern} [Trail ptn]
variable {M : Limit.Model ptn}

variable (M)

def row (i : Fin 10) (hi : 6 ≤ i) : Node M where
  T := M.t i
  weak := lt_of_lt_of_le (M.left 6 5 (by decide) (by rw [Trail.same _ (by decide)]; decide)) (M.strict.monotone hi)

def price := min (min (row M 9 (by decide)).Q (row M 8 (by decide)).Q)
  (min (row M 7 (by decide)).Q (row M 6 (by decide)).Q)

theorem positive : 0 < price M :=
  lt_min (lt_min (Node.qp _) (Node.qp _)) (lt_min (Node.qp _) (Node.qp _))

theorem raw : (frame M).Reads (price M) := by
  have h := positive M
  constructor
  · exact h
  · exact (row M 9 (by decide)).first_row rfl (by have h := M.contact 9; rw [Trail.same _ (by decide)] at h; exact h)
      ((min_le_left _ _).trans (min_le_left _ _))
  · exact (row M 8 (by decide)).second_row rfl (by have h := M.contact 8; rw [Trail.same _ (by decide)] at h; exact h)
      ((min_le_left _ _).trans (min_le_right _ _))
  · exact (row M 7 (by decide)).third_row rfl (by have h := M.contact 7; rw [Trail.same _ (by decide)] at h; exact h)
      ((min_le_right _ _).trans (min_le_left _ _))
  exact (row M 6 (by decide)).fourth_row rfl (by have h := M.contact 6; rw [Trail.same _ (by decide)] at h; exact h)
    ((min_le_right _ _).trans (min_le_right _ _))
end
end SPR.N9.Pencil

