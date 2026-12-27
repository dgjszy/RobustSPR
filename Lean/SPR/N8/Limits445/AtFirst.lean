import SPR.N8.Limits445.Threshold

/-!
# Control of the first residual logarithmic derivative
-/

namespace SPR.N8.Limits445

noncomputable section

open Scale44 Shared44 Projection445 Lower445 Window445 Hermite445

variable {B : Reading} (H : Origin B count) (A : Physical.Valid B) (L : End B)

theorem width_at (C : Reading) :
    C.L.val C.P.a = C.L.val C.P.s * C.Q.f (-C.G.a) := by
  rw [← C.scaled, show C.P.s + C.R * (-C.G.a) = C.P.a from C.first_node]

include H L

theorem radius : B.profile.σ ≤ 36 := by
  rw [Projection445.Profile.identity]
  linarith only [signed H L, boundV H L]

theorem amp (hz : B.G.z ≤ 1 / 100) :
    B.L.val B.P.s ≤ 2 * B.L.val B.P.a * B.profile.V := by
  have hu : 1 / 2 ≤ B.Q.f (-B.G.a) * B.profile.V := firstmass B.profile (signed H L) hz
  rw [width_at]
  linarith only [mul_le_mul_of_nonneg_left hu B.pos.le]

theorem first_pos (hz : B.G.z ≤ 1 / 100) : 0 < B.L.val B.P.a := by
  have hp := B.pos.trans_le (amp H L hz)
  exact pos_of_mul_pos_right (pos_of_mul_pos_left hp B.profile.Vp.le) (by norm_num)

theorem length (hz : B.G.z ≤ 1 / 100) : B.R ^ 2 ≤ 72 * B.L.val B.P.a := by
  have hh := radius H L
  change (B.R ^ 2 / B.L.val B.P.s) * B.profile.V ≤ 36 at hh
  rw [div_mul_eq_mul_div, div_le_iff₀ B.pos] at hh
  apply le_of_mul_le_mul_right _ B.profile.Vp
  linarith only [hh, amp H L hz]

theorem log_bound (hz : B.G.z ≤ 1 / 100) :
    B.R * (2 * B.P.a - 2 * B.L.m) ≤ 20 * B.L.val B.P.a := by
  linarith only [sq_nonneg (B.R - 10 * (B.P.a - B.L.m)), length H L hz,
    B.L.lower B.mean_pos.le B.P.a, first_pos H L hz]

end
end SPR.N8.Limits445
