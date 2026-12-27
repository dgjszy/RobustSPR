import SPR.N9.RatioCost.Shift

/-!
# Cubic and quartic scaling in the necessary inequality
-/
namespace SPR.N9.VContact
noncomputable section

open RatioCost

theorem transport (T : Shift) {S V H B E A C D X F : ℝ}
    (h : (S - V) * (1 - H) * (1 - B) * (E - V) * A <
      (C - V) * (1 - D) * (X - V) * F * T.w) :
    (T.Y S - T.Y V) * (1 - T.Y H) * (1 - T.Y B) * (T.Y E - T.Y V) * A <
      (T.Y C - T.Y V) * (1 - T.Y D) * (T.Y X - T.Y V) * F := by
  simp only [T.diff,T.below]
  have := T.wp
  field_simp
  linarith only [h]

end
end SPR.N9.VContact
