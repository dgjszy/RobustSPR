import SPR.N9.RiseData.Surcharge

/-!
# From the second row to a lower bound on the shifted high ratio

The division by b uses only the strict order between the first and
second rows. The initial contact itself need not be positive.
-/

noncomputable section
namespace SPR.N9.RiseData
open Pencil Pencil.Middle Split Chord9.Free FifthGain PeakPrice

variable (M : Face)

def ratio := (h M - b M) * (z M - b M) / ((l M - b M) * (I M - b M))

theorem rp : 0 < ratio M := div_pos
  (mul_pos (sub_pos.mpr (b_h M)) (sub_pos.mpr (bz M)))
  (mul_pos (sub_pos.mpr ((bz M).trans (zl M))) (sub_pos.mpr ((bz M).trans (zI M))))

theorem spent (ht : lifted M) :
    fee M (b M) * z M * (c M - b M) < (s M - c M) * ratio M * (P M - b M) := by
  have hp := sub_pos.mpr ((bR M).trans (E M).rs)
  have hi := mul_pos (sub_pos.mpr ((bz M).trans (zl M))) (sub_pos.mpr ((bz M).trans (zI M)))
  rw [ratio,← mul_div_assoc,div_mul_eq_mul_div,lt_div_iff₀ hi]
  apply lt_of_mul_lt_mul_left _ (b_pos M).le
  linarith only [mul_lt_mul_of_pos_right (second_short M) (zp M),
    mul_lt_mul_of_pos_right (early_product M ht) (mul_pos (sub_pos.mpr (b_h M)) hp)]

theorem minimum (ht : lifted M) :
    inverseMax M * surcharge M < fraction M * (budget M * ratio M) := by
  have hz := zp M
  have hc := sub_pos.mpr (cz M)
  have hd := sub_pos.mpr (R_c M)
  have hp := sub_pos.mpr ((bR M).trans (E M).rs)
  have hh := (inv_pos M).trans (fee_gt M (b_pos M).le (bz M))
  apply (fee_lower M).trans
  rw [fraction,budget]
  field_simp
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [mul_lt_mul_of_pos_right (spent M ht) (sub_pos.mpr (E M).rs),
    mul_pos (mul_pos hh hz) (mul_pos (sub_pos.mpr (bR M)) (sub_pos.mpr (cP M)))]

end SPR.N9.RiseData
end
