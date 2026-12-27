import SPR.N9.PeakPrice.AtPeak
import SPR.N9.PeakPrice.Half

/-!
# Use the shifted high price at the actual second contact

Cancelling the inverse gain removes the loss in the earlier
absolute fee estimate. The first row still uses the divided spectrum.
-/

noncomputable section
namespace SPR.N9.PeakPrice
open Pencil Pencil.Middle Split Chord9.Free FifthGain

variable (M : Face)

theorem raw (hs : s M + P M ≤ z M) :
    (h M - b M)*(z M - b M) <
      2 * inverseMax M * (l M - b M) * (I M - b M) := by
  obtain ⟨q⟩ := Secant.exists_peak M
  have hz : 0 < z M := (E M).ip
  have hb := div_lt_div_of_pos_right (bR M) hz
  have hl := (one_lt_div hz).mpr (zl M)
  have hi := (one_lt_div hz).mpr (zI M)
  have hh := (div_le_one hz).mpr hs
  rw [add_div] at hh
  have he := size q hb hl hi hh
  change (h M/z M-b M/z M)*(1-b M/z M) <
    2 * inverseMax M * (l M/z M-b M/z M) * (I M/z M-b M/z M) at he
  rw [← sub_div,← sub_div,← sub_div,
    show 1-b M/z M = (z M-b M)/z M by rw [sub_div,div_self hz.ne']] at he
  field_simp at he
  linarith only [he]

theorem second_bill (ht : lifted M) (hs : s M + P M ≤ z M) :
    z M * (c M - b M) < 2 * (s M - c M) * (P M - b M) := by
  have hb := b_pos M
  have hp := sub_pos.mpr ((bR M).trans (E M).rs)
  have hv := mul_pos (sub_pos.mpr (rb M)) (sub_pos.mpr (b_s M))
  have hi := mul_pos (sub_pos.mpr ((bz M).trans (zl M))) (sub_pos.mpr ((bz M).trans (zI M)))
  have hh := sub_pos.mpr ((bz M).trans ((zl M).trans (lh M)))
  have hz : 0 < z M := (E M).ip
  have he := mul_lt_mul_of_pos_right (fee_gt M hb.le (bz M))
    (mul_pos (mul_pos hb (sub_pos.mpr (bc M))) hi)
  apply lt_of_mul_lt_mul_right _ (mul_pos hb (mul_pos (inv_pos M) hi)).le
  linarith only [mul_lt_mul_of_pos_right (second_short M) hz,mul_lt_mul_of_pos_right he hz,
    mul_lt_mul_of_pos_right (early_product M ht) (mul_pos hh hp),
    mul_lt_mul_of_pos_left (raw M hs) (mul_pos (mul_pos hb (sub_pos.mpr ((cu M).trans (us M)))) hp)]

end SPR.N9.PeakPrice
end
