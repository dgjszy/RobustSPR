import SPR.N8.ShiftLong11.Ratios

/-!
# The long price after clearing positive denominators
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Tilt

variable {R : Frame} (D : Tilt R)
include D

theorem wide_payment :
    R.common * (R.E + R.v * R.tA * (R.z - R.m * (R.U₀ * R.wideX / R.wideY))) <
      7 / 10 * (R.n + R.v * (R.U₀ * R.wideX / R.wideY)) :=
  (D.lower_h D.wide_ratio D.wide_position).trans (mul_lt_mul_of_pos_right D.low
    (add_pos D.H.np (mul_pos D.H.vp D.wide_ratio)))

theorem wide_negative {A B : ℝ} (hb : 0 < B) (hf : R.floor = A / B) :
    160 * (R.C + R.w * R.m) *
      (R.δ * B * R.E * R.wideY + R.v * A * (R.C * R.wideY - R.m * R.wideX)) -
      7 * R.wideV * B * (R.n * R.wideY + R.v * R.U₀ * R.wideX) < 0 := by
  have hy := D.wideY_pos
  have hv := D.wideV_pos
  have hd := D.H.δp
  have hu := D.H.Upos
  have h := D.wide_payment
  rw [D.common_eq, D.H.tA_eq hf, ← D.H.C_U] at h
  field_simp at h
  linarith only [h]

theorem long_poly {a : Bool} {A B : ℝ} (he : Small33.prices a R.n R.m = (A, B)) :
    TurnTables11.long a R.C R.U₀ R.w R.m =
      160 * (R.C + R.w * R.m) *
        (R.δ * B * R.E * R.wideY + R.v * A * (R.C * R.wideY - R.m * R.wideX)) -
        7 * R.wideV * B * (R.n * R.wideY + R.v * R.U₀ * R.wideX) := by
  unfold TurnTables11.long Frame.wideV Frame.wideX Frame.wideY Frame.wideZ
  have hv : 1 - R.m = R.v := by unfold Frame.m; ring
  cases a <;>
    simp only [Small33.prices, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at he <;>
    obtain ⟨rfl, rfl⟩ := he <;>
    simp only [D.H.C_U, R.n_eq, R.E_eq, R.δ_eq, hv, pow_two] <;> rfl

end Tilt

end
end SPR.N8.Tail33
