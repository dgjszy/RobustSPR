import SPR.N9.FifthGain.ShiftThird

/-!
# An upper bound for c before the third contact is used

The first two rows charge the same pole that occurs in the low secant.
Keeping the first odd gap in that charge forces c below half the unit.
-/

noncomputable section
namespace SPR.N9.FifthGain
open Pencil Pencil.Middle Split Chord9.Free

variable (M : Face)

theorem c_pos : 0 < c M := (b_pos M).trans (bc M)

theorem low_charge_cap (ht : lifted M) :
    (s M - c M) * z M < e M * (z M - c M) := by
  have hr : 0 < r M := M.wp 1 (by decide) (by decide)
  linarith only [low_lock M (implies_rise M ht),mul_pos hr (sub_pos.mpr (sz M))]

theorem band_cap (ht : lifted M) :
    c M * (z M + 2*(P M-R M)) < z M * P M + R M * (P M-R M) := by
  have he := (R_pos M).trans (R_e M)
  have hz := sub_pos.mpr (R_z M)
  have hc := sub_pos.mpr (R_c M)
  have hp : 0 < P M - R M := sub_pos.mpr (E M).rs
  apply lt_of_mul_lt_mul_left _ he.le
  linarith only [pole M ht,mul_lt_mul_of_pos_right (low_charge_cap M ht) hp,
    mul_pos (mul_pos hc hz) (sub_pos.mpr (eP M))]

theorem below_half (ht : lifted M) : 2 * c M < z M := by
  have hp : 0 < P M - R M := sub_pos.mpr (E M).rs
  have hz : 0 < z M := (E M).ip
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ z M + 2*(P M-R M) by positivity)
  have he := mul_lt_mul_of_pos_left (total M) (R_pos M)
  linarith only [band_cap M ht,he,sq_nonneg (z M-2*R M)]

/-- The numerator of the third-row bill exceeds an explicit multiple of c. -/
theorem pole_bill (ht : lifted M) :
    c M * (P M - R M) * (2 * P M - R M) <
      z M * (P M + R M) * (P M - c M) := by
  have hh := band_cap M ht
  have he := mul_pos (R_pos M) (add_pos (show 0 < z M - P M from sub_pos.mpr (E M).si)
    (R_pos M))
  have h₁ : c M * (z M + 2*(P M-R M)) < z M * (P M+R M) := by
    linarith only [hh,he]
  have h₂ : (P M - R M) * (2 * P M - R M) < (P M - c M) * (z M + 2*(P M-R M)) := by
    linarith only [hh]
  linarith only [mul_lt_mul_of_pos_left h₂ (c_pos M),mul_lt_mul_of_pos_right h₁
    (sub_pos.mpr (cP M))]

end SPR.N9.FifthGain
end
