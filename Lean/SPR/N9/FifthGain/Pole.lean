import SPR.N9.FifthGain.EarlyRatio

/-!
# A bound for the relative location of c in the true even band

Retain the first odd gap through the second charge. The comparisons of
the two early positions now involve neither their coordinates nor a
choice of an extremizing high row.
-/

noncomputable section
namespace SPR.N9.FifthGain
open Pencil Pencil.Middle Split Chord9.Free
variable (M : Face)

theorem b_pos : 0 < b M := tp M 1 (by decide)
theorem R_pos : 0 < R M := (b_pos M).trans (bR M)
theorem P_pos : 0 < P M := (R_pos M).trans (E M).rs
theorem R_c : R M < c M := (M.cBetween true 0).1
theorem R_e : R M < e M := (Rη M).trans (ηe M)
theorem R_z : R M < z M := (E M).rs.trans (E M).si

/-- Move η to R only after the gap has been added. -/
theorem keep_odd :
    (R M - b M) * ((z M - b M) * (z M + e M - R M)) <
    (η M - b M) * (p M - b M + (e M - η M)) * z M := by
  have h₁ := mul_pos (sub_pos.mpr (bR M)) (mul_pos (b_pos M) (sub_pos.mpr (R_e M)))
  have h₂ := mul_pos (sub_pos.mpr (Rη M))
    (add_pos (sub_pos.mpr (R_z M)) (sub_pos.mpr (ηe M)))
  have h₃ := mul_pos (sub_pos.mpr ((bR M).trans (Rη M))) (sub_pos.mpr (ig M))
  have hz : 0 < z M := (E M).ip
  linarith only [h₁,mul_pos h₂ hz,mul_pos h₃ hz]

theorem charge (ht : lifted M) :
    b M * (c M - b M) * P M * (z M - b M) * (z M + e M - R M) <
      (b M - r M) * (s M - b M) * (P M - b M) * z M * z M := by
  have h₀ : 0 < z M := (E M).ip
  have h₁ := mul_lt_mul_of_pos_left (keep_odd M)
    (mul_pos (mul_pos (b_pos M) (sub_pos.mpr (bc M))) (P_pos M))
  have h₂ := mul_lt_mul_of_pos_right (sharp_b M ht) (mul_pos (P_pos M) h₀)
  have h₃ := mul_lt_mul_of_pos_left (early_cap M)
    (mul_pos (mul_pos (right_pos M) (sub_pos.mpr ((bR M).trans (E M).rs))) h₀)
  unfold leftB rightB at h₂
  unfold rightB at h₃
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr (bR M)).le
  linarith only [h₁,h₂,h₃]

theorem early_product (ht : lifted M) :
    (b M - r M) * (s M - b M) * z M < b M * (s M - c M) * (z M - b M) := by
  have hb := b_pos M
  have hc := hb.trans (bc M)
  have ha := (mul_lt_mul_of_pos_right ((bR M).trans (Rη M)) hc).trans (first_product M ht)
  have h₁ := mul_lt_mul_of_pos_right ha (sub_pos.mpr (bz M))
  have h₂ := mul_pos (mul_pos (sub_pos.mpr (rb M)) hb) (sub_pos.mpr (sz M))
  linarith only [h₁,h₂]

theorem early (ht : lifted M) :
    (c M - b M) * P M * (z M + e M - R M) <
      (s M - c M) * (P M - b M) * z M := by
  have hp := sub_pos.mpr ((bR M).trans (E M).rs)
  have hz : 0 < z M := (E M).ip
  apply lt_of_mul_lt_mul_left _ (mul_pos (b_pos M) (sub_pos.mpr (bz M))).le
  linarith only [charge M ht,mul_lt_mul_of_pos_right (early_product M ht) (mul_pos hp hz)]

/-- The relative pole location has a cap depending on the first odd root. -/
theorem pole (ht : lifted M) :
    (c M - R M) * P M * (z M + e M - R M) <
      (s M - c M) * (P M - R M) * z M := by
  have h₀ := add_pos (sub_pos.mpr (R_z M)) ((R_pos M).trans (R_e M))
  have h₁ : 0 < z M + e M - R M := by linarith only [h₀]
  have h₂ := mul_pos (sub_pos.mpr (bR M)) (sub_pos.mpr (cP M))
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr ((bR M).trans (E M).rs)).le
  linarith only [mul_lt_mul_of_pos_right (early M ht) (sub_pos.mpr (E M).rs),
    mul_pos h₂ (mul_pos (P_pos M) h₁)]

end SPR.N9.FifthGain
end
