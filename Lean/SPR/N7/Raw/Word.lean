import SPR.General.Regular.Spectrum

/-!
# The seventh-order words in one of two orientations

A switch from a positive to a negative height advances the cell.
Two initial ones preclude two final fives, since these use one
and the same source. The remaining orientation is treated by reversal.
-/

namespace SPR.N7.Raw

open General General.Regular

variable (D : Diagram 7)

/-- The universal order and gap restrictions. -/
theorem bounds :
    1 ≤ D.cell 0 ∧ D.cell 0 ≤ D.cell 1 ∧ D.cell 1 < D.cell 2 ∧
    D.cell 2 ≤ D.cell 3 ∧ D.cell 3 < D.cell 4 ∧ D.cell 4 ≤ D.cell 5 ∧
    D.cell 5 < D.cell 6 ∧ D.cell 6 ≤ D.cell 7 ∧ D.cell 7 ≤ 5 := by
  have h := D.upper 7 (D.up 7 (by decide))
  exact ⟨D.lower 0 (D.down 0 (by decide)), D.mono (by decide),
    D.switch (by decide) (D.up 1 (by decide)) (D.down 2 (by decide)), D.mono (by decide),
    D.switch (by decide) (D.up 3 (by decide)) (D.down 4 (by decide)), D.mono (by decide),
    D.switch (by decide) (D.up 5 (by decide)) (D.down 6 (by decide)), D.mono (by decide),
    by omega⟩

theorem first_unchanged {i : Fin 8} (h : D.cell i = 1 ∨ D.cell i = 5) :
    D.rows.source i = vertex D.K true false := by
  rw [D.selected]
  rcases h with h | h <;> rw [h] <;> rfl

/-- A convenient orientation puts all the surplus in the last row. -/
structure Word : Prop where
  a : D.cell 0 = 1
  b : D.cell 1 = 1
  u : D.cell 2 = 2
  v : D.cell 3 = 2
  e : D.cell 4 = 3
  f : D.cell 5 = 3
  g : D.cell 6 = 4
  last : D.cell 7 = 4 ∨ D.cell 7 = 5

theorem word_of_first (h : D.cell 1 = 1) : Word D := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, ht⟩ := bounds D
  have hu : D.cell 6 ≠ 5 := by
    intro hg
    have hf : D.cell 7 = 5 := by omega
    have ha : D.cell 0 = 1 := by omega
    let S : Finset (Fin 8) := {0, 1, 6, 7}
    have hc := D.capacity (e := true) (o := false) S (by
      intro i hi
      apply first_unchanged
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact Or.inl ha
      · exact Or.inl h
      · exact Or.inr hg
      · exact Or.inr hf)
    exact (by decide : ¬ S.card ≤ 7 / 2) hc
  constructor <;> omega

theorem word_or_late : Word D ∨ D.cell 6 = 5 := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, ht⟩ := bounds D
  by_cases h : D.cell 1 = 1
  · exact Or.inl (word_of_first D h)
  · exact Or.inr (by omega)

theorem physical_down (i : Fin 8) {q : ℕ} (hi : D.cell i = q)
    (hh : (7 - i.val) % 2 = 1) : D.actual i = q - 1 := by
  rw [Diagram.actual, if_neg (D.down i hh).not_gt, hi]

theorem physical_up (i : Fin 8) {q : ℕ} (hi : D.cell i = q)
    (hh : (7 - i.val) % 2 = 0) : D.actual i = q + 1 := by
  rw [Diagram.actual, if_pos (D.up i hh), hi]

end SPR.N7.Raw
