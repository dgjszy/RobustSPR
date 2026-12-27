import SPR.N9.ThirdFloor.Prices
import SPR.N9.ThirdFloor.Test

/-!
# The actual inverse extremal price is strictly above one third

Every field of the scalar data is constructed from a single limiting
model of the word 0123355678. This includes all compatible ties in
the extremal row, and needs no division by the initial position.
-/

noncomputable section
namespace SPR.N9.ThirdFloor
open Pencil Split Chord9.Free FifthGain
open Pencil.Middle (inverseMax inv_pos)

variable (M : Face)

def actual : Data where
  μ := inverseMax M
  R := R M / z M
  q := (z M - P M) / z M
  d := (h M - z M) / z M
  N := (K M - P M - R M) / z M
  E := (z M - e M) / z M
  T := (s M - P M) / (z M - P M)
  η := η M / z M
  U := EarlyCharge.U M
  gain := inv_pos M
  gap := div_pos (sub_pos.mpr ((zl M).trans (lh M))) (RiseData.zp M)
  root := div_pos (R_pos M) (RiseData.zp M)
  near := by
    rw [← sub_div]
    exact div_pos (RootFee.gap M) (RiseData.zp M)
  even := by
    have hz := RiseData.zp M
    field_simp
    linarith only [RootFee.even M]
  far := by
    rw [← sub_div,div_lt_div_iff_of_pos_right (RiseData.zp M)]
    linarith only [show z M < K M from (E M).ik]
  odd := div_pos ((R_pos M).trans (Rη M)) (RiseData.zp M)
  low := div_pos (sub_pos.mpr (RootFee.ze M)) (RiseData.zp M)
  offset := by
    have hz := RiseData.zp M
    field_simp
    linarith only [offset M]
  step := div_pos (sub_pos.mpr (Ps M)) (sub_pos.mpr (Pz M))
  top := (div_lt_one (sub_pos.mpr (Pz M))).mpr (sub_lt_sub_right (sz M) _)
  first := by
    have hz := RiseData.zp M
    field_simp
    linarith only [allowance M]
  fixed := by
    have hz := RiseData.zp M
    field_simp
    linarith only [fixed_cut M]
  third := by
    have hz := RiseData.zp M
    have hp := sub_pos.mpr (Pz M)
    field_simp
    linarith only [from_third M]
  fifth := by
    have hz := RiseData.zp M
    have hp := sub_pos.mpr (Pz M)
    field_simp
    linarith only [last M]
  loss := by
    rw [show 1 + (h M - z M) / z M = h M / z M by
      rw [sub_div, div_self (RiseData.zp M).ne']
      ring]
    exact loss M
  remote := by
    have hz := RiseData.zp M
    field_simp
    linarith only [remote M]
  slope := by
    have hz := RiseData.zp M
    field_simp
    linarith only [low_charge M]

/-- No low - gain branch, including equality, survives the five actual tests. -/
theorem forced : 1 / 3 < inverseMax M :=
  (actual M).above

end SPR.N9.ThirdFloor
end
