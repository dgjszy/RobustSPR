import SPR.N9.RiseData.Range

/-!
# Transferring the third-row pole and its two price estimates

The pole pays for a difference of ratios. Both upper estimates use
the same gain at zero, bounded by the first ordinary even coefficient.
-/

noncomputable section
namespace SPR.N9.RiseData
open Pencil Pencil.Middle Split Chord9.Free FifthGain PeakPrice

variable (M : Face)

theorem gp : 0 < gain M := mul_pos
  (div_pos (add_pos (P_pos M) (R_pos M)) (zp M))
  (gain_pos M ((Pu M).trans (uK M)))

theorem y_lower :
    1 - P M / z M * (z M / I M) < 1 - P M / K M := by
  apply sub_lt_sub_left
  rw [← mul_div_assoc,div_mul_cancel₀ _ (zp M).ne']
  exact div_lt_div_of_pos_left (P_pos M) (ip M) (IK M)

theorem pole (ht : lifted M) :
    budget M + P M / z M - 1 ≤ slack M * gain M := by
  have hz := zp M
  have hc := sub_pos.mpr (R_c M)
  have hv := gain_pos M ((Pu M).trans (uK M))
  have ha : (z M - c M) * (P M - R M) < 2 * z M * (c M - R M) :=
    half_price M ht
  rw [budget,gain]
  field_simp
  apply le_of_mul_le_mul_left _ hz
  linarith only [mul_lt_mul_of_pos_left (paid_pole M ht) (sub_pos.mpr (R_z M)),
    mul_lt_mul_of_pos_right ha (mul_pos (R_pos M) (mul_pos (slack_pos M) hv))]

theorem scaled : V M 0 * ((P M + R M) / z M) < 1 := by
  rw [← mul_div_assoc,div_lt_one (zp M),add_comm]
  exact top_cap M

theorem straight : gain M * (1 - P M / K M) ≤ 1 := by
  have hk : 0 < K M := (E M).kp
  have hh : V M (P M) * (1 - P M / K M) < V M 0 := by
    field_simp
    linarith only [tilt M (P_pos M) ((Pu M).trans (uK M))]
  rw [gain]
  linarith only [scaled M,mul_lt_mul_of_pos_left hh
    (div_pos (add_pos (P_pos M) (R_pos M)) (zp M))]

theorem square :
    4 * gain M * (1 - P M / K M) ≤
      (2 - P M / z M - R M / z M + (1 - P M / K M)) ^ 2 := by
  let w := 2 - P M / z M - R M / z M + (1 - P M / K M)
  have hh := mul_lt_mul_of_pos_left (pole_square M)
    (div_pos (add_pos (P_pos M) (R_pos M)) (zp M))
  have ht := mul_le_mul_of_nonneg_right (scaled M).le (sq_nonneg w)
  unfold w at ht
  unfold gain
  linarith only [hh,ht]

end SPR.N9.RiseData
end
