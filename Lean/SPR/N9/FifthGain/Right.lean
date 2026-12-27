import SPR.N9.FifthGain.Left
import SPR.N9.FifthGain.ThirdLift

/-!
# Opposite bounds for the relative position of the second weak root

When 8P ≤ z, the third row is before z/4. This keeps the moving even
gain small enough to force the pole above the lower third of the band.
The first two rows required the opposite strict inequality.
-/

noncomputable section
namespace SPR.N9.FifthGain
open Pencil Pencil.Middle Split Chord9.Free

variable (M : Face)

theorem tilt_z :
    V M (u M) * (z M - u M) < V M 0 * z M := by
  have hz : 0 < z M := (E M).ip
  have hu := u_pos M
  have hk : z M < K M := (E M).ik
  have hv := gain_pos M (uK M)
  apply lt_of_mul_lt_mul_right _ (hz.trans hk).le
  linarith only [mul_lt_mul_of_pos_right (tilt M hu (uK M)) hz,
    mul_pos (mul_pos hv hu) (sub_pos.mpr hk)]

theorem near (ht : lifted M) (hs : 8 * P M ≤ z M) : 4 * u M < z M := by
  have hc : c M < P M := cP M
  linarith only [gap_small M ht,us M,hc,hs]

theorem moving_cap (ht : lifted M) (hs : 8 * P M ≤ z M) :
    3 * V M (u M) * (P M + R M) < 4 * z M := by
  have hz : 0 < z M := (E M).ip
  have hp := add_pos (R_pos M) (P_pos M)
  have hv := mul_pos (gain_pos M (uK M)) hp
  apply lt_of_mul_lt_mul_left _ hz.le
  linarith only [mul_lt_mul_of_pos_right (tilt_z M) hp,
    mul_lt_mul_of_pos_right (top_cap M) hz,mul_lt_mul_of_pos_left (near M ht hs) hv]

theorem late_fraction (ht : lifted M) (hs : 8 * P M ≤ z M) :
    3 * (P M + R M) * (u M - c M) < 4 * c M * (u M - R M) := by
  have hz : 0 < z M := (E M).ip
  have hp := add_pos (P_pos M) (R_pos M)
  have hc := (b_pos M).trans (bc M)
  apply lt_of_mul_lt_mul_left _ hz.le
  linarith only [mul_lt_mul_of_pos_left (third_c M ht) hp,
    mul_lt_mul_of_pos_right (moving_cap M ht hs) (mul_pos hc (sub_pos.mpr (Ru M)))]

theorem upper_third (ht : lifted M) (hs : 8 * P M ≤ z M) :
    P M - R M < 3 * (c M - R M) := by
  by_contra! h
  have h₁ : 2 * c M < P M + R M := by
    have hp : R M < P M := (E M).rs
    linarith only [h,hp]
  have h₂ : 2 * (u M - R M) < 3 * (u M - c M) := by
    linarith only [h,Pu M]
  have hc := (b_pos M).trans (bc M)
  linarith only [late_fraction M ht hs,mul_lt_mul_of_pos_right h₁ (sub_pos.mpr (cu M)),
    mul_lt_mul_of_pos_left h₂ hc]

/-- A joint obstruction on the full limit model, including a possible zero first point. -/
theorem first_eighth (ht : lifted M) : z M < 8 * P M := by
  by_contra! hs
  exact (lower_third M ht hs).not_ge (upper_third M ht hs).le

/-- If the root is in the first eighth, the fifth value of ψ must fall. -/
theorem must_fall (hs : 8 * P M ≤ z M) : ψ M (f M) < ψ M (a M) := by
  by_contra! h
  exact hs.not_gt (first_eighth M ((lifted_iff M).mpr h))

end SPR.N9.FifthGain
end
