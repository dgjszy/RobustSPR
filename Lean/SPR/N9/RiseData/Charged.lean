import SPR.N9.RiseData.High
import SPR.N9.RiseData.Spending
import SPR.N9.RiseData.Transfer

/-!
# All high distances at the same peak and the same early node

First transfer the charge without weakening either distance. Then the
first-row floor pays for the square at this node.
-/

noncomputable section
namespace SPR.N9.RiseData
open Pencil Pencil.Middle Split Chord9.Free FifthGain PeakPrice

variable (M : Face)

theorem ratio_eq :
    ratio M * ((PeakPrice.left M - shift M) * (PeakPrice.right M - shift M)) =
      (PeakPrice.top M - shift M) * (1 - shift M) := by
  have hz := zp M
  have hl := sub_pos.mpr ((bz M).trans (zl M))
  have hi := sub_pos.mpr ((bz M).trans (zI M))
  change ratio M * ((l M / z M - b M / z M) * (I M / z M - b M / z M)) =
    (h M / z M - b M / z M) * (1 - b M / z M)
  rw [← sub_div,← sub_div,← sub_div,ratio]
  field_simp

variable {M} (q : Secant.Peak M)

theorem joint_pos : 0 < joint q := by
  have hh := (second_rate M).trans (Chord9.joint_right q)
  exact sub_pos.mpr ((lt_add_of_pos_right _ (dp M)).trans hh)

theorem correction :
    joint q / (1 - joint q * q.x) * (1 - shift M) ≤
      joint q / (1 - Chord9.joint q * q.x) := by
  have hj := joint_pos q
  have hd := sub_pos.mpr (joint_small q)
  apply le_trans (mul_le_of_le_one_right (div_pos hj hd).le
    (sub_le_self _ (shift_pos M).le))
  apply div_le_div_of_nonneg_left hj.le (sub_pos.mpr (joint_prod q))
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right
    (sub_le_self _ (shift_pos M).le) q.xp.le) _

theorem paid :
    ratio M * Secant.highPair M q.x <
      RiseCover.pair (joint q / (1 - joint q * q.x)) (highL q) (highR q) := by
  apply transfer (sub_pos.mpr (shift_lt M)) (sub_pos.mpr (left_shift M))
    (sub_pos.mpr (right_shift M)) (low_left q) (low_right q) (left_paid q)
    (right_paid q) (ratio_eq M) (correction q)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact joint_estimate q (shift_prod q)

theorem bill (ht : lifted M) :
    surcharge M * (1 - P M / z M * q.x) ^ 2 <
      fraction M * (budget M *
        RiseCover.pair (joint q / (1 - joint q * q.x)) (highL q) (highR q)) := by
  have h₁ := mul_lt_mul_of_pos_left (peak_floor q ht) (rp M)
  have h₂ := mul_lt_mul_of_pos_right (minimum M ht) (sq_pos_of_pos (wx q))
  have hh := mul_pos (fp M) (budget_pos M)
  apply lt_of_mul_lt_mul_left _ (inv_pos M).le
  linarith only [h₂,mul_lt_mul_of_pos_left h₁ hh,
    mul_lt_mul_of_pos_left (paid q) (mul_pos hh (inv_pos M))]

end SPR.N9.RiseData
end
