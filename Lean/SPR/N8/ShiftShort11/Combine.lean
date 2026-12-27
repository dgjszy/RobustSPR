import SPR.N8.ShiftShort11.Raise

/-!
# Payment inequality with a movable intercept and seventh price
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Frame

variable (R : Frame)

/-- Necessary inequality obtained after raising P to D.
The argument u retains a possible loss at the seventh contact. -/
def ShiftDemand (d a b u : ℝ) : Prop :=
  R.z < (d + (1 - a) * R.m) * (R.E * R.C * (R.Q + R.z) / (d + b * R.m) +
    R.m * R.Q / (u * R.base)) / ((R.C + R.m) * (R.Q + R.E))

end Frame

namespace Test

variable {R : Frame} (T : Test R) (H : Valid R)

include H

theorem shift_combine {d a b u : ℝ} (hab : 1 ≤ a + b) (hv : a * R.m ≤ T.V)
    (hs : (a + b) * R.m ≤ T.V + T.X) (he : T.e ≤ 1 + d)
    (hx : 0 < T.e - 1 + T.X) (hu : 0 < u)
    (hy : u * R.priceY ≤ (R.y - T.e + T.J R.y) / (R.p - R.y)) :
    R.ShiftDemand d a b u := by
  have hw : T.Z ≤ d + (1 - a) * R.m := by
    unfold Z Frame.m at *
    linarith only [he, hv]
  have h₁ := T.shift_first H hab hv hs he hx
  have h₂ := T.raised_second H hu hy (T.Zpos H hx) hw
  have h₃ := add_lt_add (mul_lt_mul_of_pos_left h₁ H.Ep) (mul_lt_mul_of_pos_left h₂ H.mp)
  rw [← H.split_z] at h₃
  refine h₃.trans_eq ?_
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end Test

end
end SPR.N8.Tail33
