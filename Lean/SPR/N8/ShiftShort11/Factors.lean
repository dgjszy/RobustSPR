import SPR.N8.Turn11.Prices

/-!
# The positive common denominators of the shifted margin
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Frame

variable (R : Frame)

def turnD₁ (A B : ℝ) := R.turnZ * R.turnR * (R.U₀ * R.δ * B) + 126 * R.m * A

def turnD₂ := R.n * (R.n * (R.n + R.m) + R.m) * R.E * R.turnR * R.turnL

def turnJ := (1 - R.U₀ * R.w) * R.U₀ * R.δ * ((R.n + R.m) ^ 2 - R.m)*
    (R.turnZ * R.turnR + 14 * R.m * (R.turnR - 9))

end Frame

namespace Tilt

variable {R : Frame} (D : Tilt R)
include D

theorem turnD₁_pos {A B : ℝ} (ha : 0 < A) (hb : 0 < B) : 0 < R.turnD₁ A B :=
  add_pos (mul_pos (mul_pos D.Z_pos D.Rp) (mul_pos (mul_pos D.H.Upos D.H.δp) hb))
    (mul_pos (mul_pos (by norm_num) D.H.mp) ha)

theorem turnD₂_pos : 0 < R.turnD₂ :=
  mul_pos (mul_pos (mul_pos (mul_pos D.H.np
    (add_pos (mul_pos D.H.np (add_pos D.H.np D.H.mp)) D.H.mp)) D.H.Ep) D.Rp) D.L_pos

theorem turn_den₁ {A B : ℝ} (hb : 0 < B) (hf : R.floor = A / B) :
    (R.turnA * R.tA + R.turnA - 1) * R.E / (R.turnZ / 14 + R.turnA * R.tA * R.m) =
      14 * (9 * A - (R.turnR - 9) * (R.U₀ * R.δ * B)) * R.E / R.turnD₁ A B := by
  have hu := D.H.Upos
  have hd := D.H.δp
  have hr := D.Rp
  rw [D.H.tA_eq hf, Frame.turnD₁, Frame.turnA]
  field_simp
  ring

theorem turn_den₂ :
    (1 - R.U₀ * R.w) * (R.turnZ / 14 + (1 - R.turnA) * R.m) / (R.turnL / 14 * R.base) =
      R.C * (R.turnJ / R.turnD₂) := by
  rw [← div_div, ← mul_one_div _ R.base, D.H.base_eq, Frame.turnA, Frame.turnJ, Frame.turnD₂,
    ← D.H.C_U]
  have hn := D.H.np
  have hm := D.H.mp
  have hx := D.H.Ep
  have hr := D.Rp
  have hl := D.L_pos
  field_simp
end Tilt

end
end SPR.N8.Tail33
