import SPR.N9.FifthGain.TruePrice

/-!
# Excluding the entire upper quarter on the rising branch

The third-row bill exceeds the available price after a single scalar
comparison. Equality at 4P = 3z is included.
-/

noncomputable section
namespace SPR.N9.FifthGain
open Pencil Pencil.Middle Split Chord9.Free

variable (M : Face)

theorem discounted_square (ht : lifted M) (hp : 3*z M ≤ 4*P M) :
    slack M * V M (P M) < V M 0 * (2 * P M / z M - R M / z M) := by
  have hz : 0 < z M := (E M).ip
  have hk : 0 < K M := (E M).kp
  have hr := div_pos (R_pos M) hz
  have hs : R M / z M + P M / z M < 1 := by
    rw [← add_div,div_lt_one hz]
    exact total M
  have h₀ : 3 ≤ 4 * (P M / z M) := by
    rw [← mul_div_assoc,le_div_iff₀ hz]
    exact hp
  have hy := sub_pos.mpr ((div_lt_one hk).mpr ((Pu M).trans (uK M)))
  have hu := sub_lt_self 1 (div_pos (P_pos M) hk)
  have hh := quarter hr hs h₀ hy hu (slack_unit M ht).le (slack_K M ht).le
  rw [mul_div_assoc]
  apply lt_of_mul_lt_mul_right _ hy.le
  linarith only [mul_lt_mul_of_pos_left (pole_square M) (slack_pos M),
    mul_lt_mul_of_pos_left hh (gain_pos M hk)]

/-- The two ordinary widths and the first five real rows exclude this
entire range of the second true even root. -/
theorem upper_quarter (ht : lifted M) : 4 * P M < 3 * z M := by
  by_contra! hp
  have hh := discounted_square M ht hp
  have hz : 0 < z M := (E M).ip
  have hr : R M < P M := (E M).rs
  have hs := add_pos (P_pos M) (R_pos M)
  have hd : 0 < 2 * P M - R M := by linarith only [P_pos M,hr]
  rw [← sub_div,← mul_div_assoc,lt_div_iff₀ hz] at hh
  linarith only [mul_lt_mul_of_pos_right (must_pay M ht) hz,
    mul_lt_mul_of_pos_right hh hs,mul_lt_mul_of_pos_right (top_cap M) hd]

theorem interior (ht : lifted M) : z M < 8 * P M ∧ 4 * P M < 3 * z M :=
  ⟨first_eighth M ht,upper_quarter M ht⟩

end SPR.N9.FifthGain
end
