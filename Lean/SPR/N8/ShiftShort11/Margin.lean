import SPR.N8.ShiftShort11.Combine

/-!
# Cancellation of the positive distance m after moving the intercept
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Frame

variable (R : Frame)

def shiftMargin (d a b u : ℝ) :=
  R.z * (1 + R.w) + R.U₀ * R.w * R.m - R.C +
    R.C * ((b + a - 1) * R.E / (d + b * R.m)) -
    (1 - R.U₀ * R.w) * (d + (1 - a) * R.m) / (u * R.base)

end Frame

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem full_shiftMargin {d a b u : ℝ} (hd : 0 < d) (hb : 0 < b) :
    R.shiftMargin d a b u * ((R.Q + R.z) * R.m) =
      R.z * ((R.C + R.m) * (R.Q + R.E)) - (d + (1 - a) * R.m) *
        (R.E * R.C * (R.Q + R.z) / (d + b * R.m) + R.m * R.Q / (u * R.base)) := by
  have hp := add_pos hd (mul_pos hb H.mp)
  have h₁ : R.C * ((b + a - 1) * R.E / (d + b * R.m)) * ((R.Q + R.z) * R.m) =
      R.E * R.C * (R.Q + R.z) -
        (d + (1 - a) * R.m) * (R.E * R.C * (R.Q + R.z) / (d + b * R.m)) := by
    field_simp
    ring
  have h₂ : (1 - R.U₀ * R.w) * (d + (1 - a) * R.m) / (u * R.base) * ((R.Q + R.z) * R.m) =
      (d + (1 - a) * R.m) * (R.m * R.Q / (u * R.base)) := by
    conv_rhs => rw [← H.UQ]
    ring
  rw [Frame.shiftMargin, sub_mul, add_mul, h₁, h₂, ← mul_assoc _ (R.Q + R.z), H.step_margin]
  ring

theorem necessary_shiftMargin {d a b u : ℝ} (hd : 0 < d) (hb : 0 < b) (h : R.ShiftDemand d a b u) :
    R.shiftMargin d a b u < 0 := by
  have hu := mul_pos (add_pos H.Qp H.zp) H.mp
  apply lt_of_mul_lt_mul_right _ hu.le
  rw [zero_mul, H.full_shiftMargin hd hb, sub_neg]
  rwa [Frame.ShiftDemand, lt_div_iff₀ (mul_pos (add_pos H.Cp H.mp) (add_pos H.Qp H.Ep))]
    at h

end Valid

end
end SPR.N8.Tail33
