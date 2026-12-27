import SPR.N8.Short33.Branches

/-!
# Eliminating the positive denominators in the finite comparison
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Frame

variable (R : Frame) (l h A B : ℝ)

def D₁ := R.z * (l + h) * (R.U₀ * R.δ * B) + l * R.m * A
def D₂ := R.n * (R.n * (R.n + R.m) + R.m) * R.E * (l + h)
def rem (l h : ℝ) := (1 - R.U₀ * R.w) * R.U₀ * R.δ *
    ((R.n + R.m) ^ 2 - R.m) * (R.z * (l + h) + R.m * h)

end Frame

namespace Valid

variable {R : Frame} (H : Valid R)

include H

variable {l h A B : ℝ}

theorem D₁p (hl : 0 < l) (hh : 0 ≤ h) (ha : 0 < A) (hb : 0 < B) :
    0 < R.D₁ l h A B :=
  add_pos (mul_pos (mul_pos H.zp (add_pos_of_pos_of_nonneg hl hh))
    (mul_pos (mul_pos H.Upos H.δp) hb)) (mul_pos (mul_pos hl H.mp) ha)

theorem D₂p (hl : 0 < l) (hh : 0 ≤ h) : 0 < R.D₂ l h :=
  mul_pos (mul_pos (mul_pos H.np (add_pos (mul_pos H.np (add_pos H.np H.mp)) H.mp))
    H.Ep) (add_pos_of_pos_of_nonneg hl hh)

theorem den₁ (hl : 0 < l) (hh : 0 ≤ h) (hb : 0 < B) (hf : R.floor = A / B) :
    (l / (l + h) * R.tA + l / (l + h) - 1) * R.E / (R.z + l / (l + h) * R.tA * R.m) =
      (l * A - h * (R.U₀ * R.δ * B)) * R.E / R.D₁ l h A B := by
  have he := add_pos_of_pos_of_nonneg hl hh
  have hu := H.Upos
  have hd := H.δp
  rw [H.tA_eq hf, Frame.D₁]
  field_simp
  ring

theorem den₂ (hl : 0 < l) (hh : 0 ≤ h) :
    (1 - R.U₀ * R.w) * (R.z + (1 - l / (l + h)) * R.m) / R.base =
      R.C * (R.rem l h / R.D₂ l h) := by
  have he := add_pos_of_pos_of_nonneg hl hh
  rw [← mul_one_div _ R.base, H.base_eq, Frame.rem, Frame.D₂]
  have hc := H.C_U
  rw [← hc]
  have hn := H.np
  have hm := H.mp
  have hx := H.Ep
  field_simp
  ring

end Valid

end
end SPR.N8.Tail33
