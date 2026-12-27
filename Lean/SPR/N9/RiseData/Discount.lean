import SPR.N9.RiseData.Loss

/-!
# A common deficit controls the third-row slack

Both estimates on the weak root follow from its harmonic bound.
The separate estimate on the first odd pole is unnecessary here.
-/

noncomputable section
namespace SPR.N9.RiseData
open Pencil Pencil.Middle Split Chord9.Free FifthGain PeakPrice

variable (M : Face)

theorem harmonic (ht : lifted M) :
    s M * (z M + P M) < 2 * P M * z M := by
  have hz := zp M
  linarith only [odd_harmonic M ht,
    mul_lt_mul_of_pos_right (eP M) (add_pos hz (sub_pos.mpr (sz M)))]

theorem arithmetic (ht : lifted M) : z M - P M < 2 * (z M - s M) := by
  apply lt_of_mul_lt_mul_left _ (add_pos (zp M) (P_pos M)).le
  linarith only [harmonic M ht,sq_nonneg (z M - P M)]

theorem loss (ht : lifted M) :
    base M * (z M + P M) * c M * (z M - P M) <
      4 * P M * z M * deficit M := by
  have hd : 0 < deficit M := sub_pos.mpr (fraction_small M ht)
  have hs := add_pos (zp M) (P_pos M)
  linarith only [mul_lt_mul_of_pos_right (harmonic M ht) hd,
    mul_lt_mul_of_pos_left (arithmetic M ht) (mul_pos (mul_pos (base_pos M) hs) (c_pos M)),
    mul_lt_mul_of_pos_left (deficit_row M ht) hs]

theorem discount (ht : lifted M) :
    slack M ≤ 1 - (P M / z M - delta M) * (1 + P M / z M) / (4 * (P M / z M)) := by
  have hz := zp M
  have hp := P_pos M
  have hc := c_pos M
  have hh := sub_pos.mpr (Pz M)
  have ht' := loss M ht
  unfold base deficit at ht'
  rw [slack,delta]
  field_simp
  linarith only [ht']

end SPR.N9.RiseData
end
