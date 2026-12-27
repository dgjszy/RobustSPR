import SPR.N8.ShiftShort11.Factors
import SPR.N8.ShiftShort11.Margin
import SPR.N8.TurnTables11.Apply

/-!
# Identification of the polynomial with the shifted margin
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Tilt

variable {R : Frame} (D : Tilt R)
include D

theorem short_poly {a : Bool} {A B : ℝ} (he : Small33.prices a R.n R.m = (A, B)) :
    TurnTables11.short a R.C R.U₀ R.w R.m =
      (R.z * (1 + R.w) + R.U₀ * R.w * R.m - R.C) * R.turnD₁ A B * R.turnD₂ +
        R.C * (14 * (9 * A - (R.turnR - 9) * (R.U₀ * R.δ * B)) * R.E * R.turnD₂ -
          R.turnD₁ A B * R.turnJ) := by
  unfold TurnTables11.short Frame.turnD₁ Frame.turnD₂ Frame.turnJ Frame.turnZ Frame.turnL
    Frame.turnR Frame.turnF
  cases a <;>
    simp only [Small33.prices, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at he <;>
    obtain ⟨rfl, rfl⟩ := he <;>
    simp only [D.H.C_U, R.n_eq, R.E_eq, R.δ_eq, pow_two] <;> rfl

theorem short_eq {a : Bool} {A B : ℝ} (he : Small33.prices a R.n R.m = (A, B))
    (ha : 0 < A) (hb : 0 < B) (hf : R.floor = A / B) :
    TurnTables11.short a R.C R.U₀ R.w R.m =
      R.shiftMargin (R.turnZ / 14) R.turnA (R.turnA * R.tA) (R.turnL / 14) *
        R.turnD₁ A B * R.turnD₂ := by
  rw [D.short_poly he, Frame.shiftMargin, D.turn_den₁ hb hf, D.turn_den₂]
  have h₁ := D.turnD₁_pos ha hb
  have h₂ := D.turnD₂_pos
  field_simp
  ring

end Tilt

end
end SPR.N8.Tail33
