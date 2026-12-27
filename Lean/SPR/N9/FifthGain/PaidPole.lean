import SPR.N9.FifthGain.OddShift

/-!
# The compensated third contact and the bill for the second pole

The low factor is kept up to the last comparison. This is what lets
the odd and even ordinary coefficients constrain the same reading.
-/

noncomputable section
namespace SPR.N9.FifthGain
open Pencil Pencil.Middle Split Chord9.Free

variable (M : Face)

theorem shift_exact (ht : lifted M) :
    (s M-u M) * ((z M-P M)*(K M-P M)) <
      (s M-P M) * ((z M-u M)*(K M-u M)) := by
  linarith only [mul_lt_mul_of_pos_right (shift_gap M ht) (sub_pos.mpr (Pu M))]

theorem paid_shift (ht : lifted M) :
    (u M-c M) * (z M-P M) < (s M-P M)*(u M-R M)*V M (P M) := by
  have hk := sub_pos.mpr ((Pu M).trans (uK M))
  have hu := sub_pos.mpr (uz M)
  have hr := sub_pos.mpr (Ru M)
  have hp := sub_pos.mpr (Pz M)
  have hs := sub_pos.mpr (Ps M)
  apply lt_of_mul_lt_mul_right _ (mul_pos hu hk).le
  linarith only [mul_lt_mul_of_pos_right (third_short M ht) (mul_pos hp hk),
    mul_lt_mul_of_pos_right (shift_exact M ht) (mul_pos hr (gain_pos M (uK M))),
    mul_lt_mul_of_pos_left (tilt_both M (Pu M) (uK M)) (mul_pos (mul_pos hs hu) hr)]

theorem paid_pole (ht : lifted M) :
    z M * (P M - c M) < slack M * c M * (P M - R M) * V M (P M) := by
  have hr := sub_pos.mpr (Ru M)
  have hz : 0 < z M := (E M).ip
  have hp : 0 < P M - R M := sub_pos.mpr (E M).rs
  have hc := c_pos M
  have hd := sub_pos.mpr (Pz M)
  have h₁ : (P M-c M)*(z M-P M) < (s M-P M)*(P M-R M)*V M (P M) := by
    apply lt_of_mul_lt_mul_right _ hr.le
    linarith only [mul_lt_mul_of_pos_right (paid_shift M ht) hp,
      mul_pos (mul_pos hd (sub_pos.mpr (Pu M))) (sub_pos.mpr (R_c M))]
  have he : slack M * (c M * (z M - P M)) = z M * (s M - P M) :=
    div_mul_cancel₀ _ (mul_pos hc hd).ne'
  apply lt_of_mul_lt_mul_right _ hd.le
  have hh := congrArg (fun t : ℝ => t * (P M-R M) * V M (P M)) he
  dsimp only at hh
  linarith only [mul_lt_mul_of_pos_left h₁ hz,hh]

/-- A necessary condition with no contact coordinates or high weak roots. -/
theorem must_pay (ht : lifted M) :
    2 * P M - R M < slack M * V M (P M) * (P M + R M) := by
  have hp : 0 < P M - R M := sub_pos.mpr (E M).rs
  apply lt_of_mul_lt_mul_left _ (mul_pos (c_pos M) hp).le
  linarith only [pole_bill M ht,
    mul_lt_mul_of_pos_right (paid_pole M ht) (add_pos (P_pos M) (R_pos M))]

end SPR.N9.FifthGain
end
