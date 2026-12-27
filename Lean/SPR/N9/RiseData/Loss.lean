import SPR.N9.RiseData.Range

/-!
# The loss at the first weak odd root

The same deficit is used to bound both the low pole ratio and the
discount at the third contact. No normalization is needed until the
last step.
-/

noncomputable section
namespace SPR.N9.RiseData
open Pencil Pencil.Middle Split Chord9.Free FifthGain PeakPrice

variable (M : Face)

def deficit := P M * (z M - c M) - z M * (s M - c M)
def base := P M - (e M - η M)
def mass := (P M + R M) * z M + 2 * P M * (z M - R M)

theorem sp : 0 < s M := (P_pos M).trans (Ps M)
theorem base_pos : 0 < base M := by
  unfold base
  linarith only [eP M,R_pos M,Rη M]

theorem mass_pos : 0 < mass M := add_pos
  (mul_pos (add_pos (P_pos M) (R_pos M)) (zp M))
  (mul_pos (mul_pos (by norm_num) (P_pos M)) (sub_pos.mpr (R_z M)))

theorem fraction_small (ht : lifted M) :
    z M * (s M - c M) < P M * (z M - c M) := by
  linarith only [low_charge_cap M ht,
    mul_lt_mul_of_pos_right (eP M) (sub_pos.mpr (cz M))]

theorem deficit_row (ht : lifted M) :
    base M * c M * (z M - s M) < deficit M * s M := by
  unfold base deficit
  linarith only [mul_lt_mul_of_pos_right (low_lock M (implies_rise M ht)) (sp M),
    mul_lt_mul_of_pos_right (first_product M ht) (sub_pos.mpr (sz M)),
    mul_pos (mul_pos (zp M) (sub_pos.mpr (eP M))) (sub_pos.mpr (cs M))]

theorem mass_row (ht : lifted M) :
    s M * (P M + R M) * z M < c M * mass M := by
  unfold mass
  linarith only [mul_lt_mul_of_pos_right (fraction_small M ht)
    (add_pos (P_pos M) (R_pos M)),
    mul_lt_mul_of_pos_left (half_price M ht) (P_pos M)]

theorem deficit_mass (ht : lifted M) :
    base M * (P M + R M) * (z M - s M) * z M < deficit M * mass M := by
  apply lt_of_mul_lt_mul_right _ (sp M).le
  linarith only [mul_lt_mul_of_pos_left (mass_row M ht)
    (mul_pos (base_pos M) (sub_pos.mpr (sz M))),
    mul_lt_mul_of_pos_right (deficit_row M ht) (mass_pos M)]

theorem low (ht : lifted M) :
    (P M / z M - delta M) * (P M / z M + R M / z M) * (1 - fraction M) ≤
      (P M / z M - fraction M) *
        (P M / z M + R M / z M + 2 * (P M / z M) * (1 - R M / z M)) := by
  have hz := zp M
  have hc := sub_pos.mpr (cz M)
  have hh := deficit_mass M ht
  unfold deficit base mass at hh
  rw [fraction,delta]
  field_simp
  linarith only [hh]

end SPR.N9.RiseData
end
