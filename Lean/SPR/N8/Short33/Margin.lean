import SPR.N8.Short33.Price
import SPR.N8.Small33.Apply

/-!
# Dividing out the two positive distances from v and q to 1
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Frame

variable (R : Frame)

def margin (a b : ℝ) :=
  R.z * (1 + R.w) + R.U₀ * R.w * R.m - R.C +
    R.C * ((b + a - 1) * R.E / (R.z + b * R.m)) -
    (1 - R.U₀ * R.w) * (R.z + (1 - a) * R.m) / R.base

end Frame

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem Cw : R.w * (R.Q + R.z) = R.C := by
  have h := sub_pos.mpr H.q1
  rw [Frame.w, show R.Q + R.z = R.q - 1 by unfold Frame.Q Frame.z; ring]
  exact div_mul_cancel₀ _ h.ne'

theorem UQ : (1 - R.U₀ * R.w) * (R.Q + R.z) = R.Q := by
  rw [sub_mul, one_mul, mul_assoc, H.Cw, Frame.U₀, div_mul_cancel₀ _ H.Cp.ne']
  ring

theorem step_margin :
    (R.z * (1 + R.w) + R.U₀ * R.w * R.m - R.C) * (R.Q + R.z) * R.m =
      R.z * (R.C + R.m) * (R.Q + R.E) - R.E * R.C * (R.Q + R.z) := by
  have he : R.E = R.z + R.m := by unfold Frame.E Frame.z Frame.m; ring
  rw [he]
  linarith only [congrArg (fun x => R.z * R.m * x) H.Cw,
    congrArg (fun x => R.m ^ 2 * x) H.UQ]

theorem full_margin {a b : ℝ} (hb : 0 < b) :
    R.margin a b * ((R.Q + R.z) * R.m) =
      R.z * ((R.C + R.m) * (R.Q + R.E)) - (R.z + (1 - a) * R.m) *
        (R.E * R.C * (R.Q + R.z) / (R.z + b * R.m) + R.m * R.Q / R.base) := by
  have hp := add_pos H.zp (mul_pos hb H.mp)
  have h₁ : R.C * ((b + a - 1) * R.E / (R.z + b * R.m)) * ((R.Q + R.z) * R.m) =
      R.E * R.C * (R.Q + R.z) -
        (R.z + (1 - a) * R.m) * (R.E * R.C * (R.Q + R.z) / (R.z + b * R.m)) := by
    field_simp
    ring
  have h₂ : (1 - R.U₀ * R.w) * (R.z + (1 - a) * R.m) / R.base * ((R.Q + R.z) * R.m) =
      (R.z + (1 - a) * R.m) * (R.m * R.Q / R.base) := by
    conv_rhs => rw [← H.UQ]
    ring
  rw [Frame.margin, sub_mul, add_mul, h₁, h₂, ← mul_assoc _ (R.Q + R.z), H.step_margin]
  ring

theorem necessary_margin {a b : ℝ} (hb : 0 < b) (h : R.Demand a b 1) :
    R.margin a b < 0 := by
  have hu := mul_pos (add_pos H.Qp H.zp) H.mp
  apply lt_of_mul_lt_mul_right _ hu.le
  rw [zero_mul, H.full_margin hb, sub_neg]
  rwa [Frame.Demand, one_mul, lt_div_iff₀ (mul_pos (add_pos H.Cp H.mp) (add_pos H.Qp H.Ep))]
    at h

end Valid

end
end SPR.N8.Tail33
