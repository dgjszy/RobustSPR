import SPR.N9.SecantCap.Offset
import SPR.N9.SecantCap.Budget

/-!
# Lower price from the third contact of the regular word

The true odd displacement is bounded before dividing by q.
No lower bound on q itself is required.
-/

noncomputable section
namespace SPR.N9.SecantCap
open Pencil Split Chord9.Free FifthGain
open Pencil.Middle (inverseMax inv_pos)

variable (M : Face)
open EarlyCharge (U up below_one)

/-- The small-share branch in original units. -/
def small := 50 * (R M + z M * U M) ≤ z M

theorem cut (hs : small M) :
    49 * z M ≤ 50 * ((z M - R M) * (1 - U M)) := by
  unfold small at hs
  linarith only [hs,mul_pos (R_pos M) (up M)]

theorem price (hs : small M) :
    quota M * rate (far M) < RootFee.price M * (1 - U M) := by
  have hz := RiseData.zp M
  have hj := fp M
  have hu := sub_pos.mpr (below_one M)
  have hd := sub_pos.mpr ((ηe M).trans ((RootFee.ze M).trans ((zI M).trans (H M).ik)))
  have hk : 0 < k M - P M := sub_pos.mpr ((Pz M).trans ((zI M).trans (H M).ik))
  have ht := mul_lt_mul_of_pos_right (PeakChord.price M) hu
  have ha := mul_le_mul_of_nonneg_right (cut M hs) hk.le
  have hb := mul_lt_mul_of_pos_right (quota_discount M) hz
  rw [div_mul_eq_mul_div,lt_div_iff₀ hd] at hb
  apply lt_of_mul_lt_mul_right _ (mul_pos hz hd).le
  unfold rate RootFee.price
  linarith only [ht,ha,hb]

theorem from_third :
    near M * (RootFee.price M * (1 - U M)) < (s M - P M) / (z M - e M) := by
  have hh := sp M
  have hs := RootFee.sp M
  have ht := EarlyCharge.third M
  rw [near,div_mul_eq_mul_div,div_lt_div_iff₀ hh (sub_pos.mpr (RootFee.ze M))]
  apply lt_of_mul_lt_mul_left _ hs.le
  unfold span at *
  linarith only [ht,mul_pos (mul_pos (RootFee.rp M) hh) (sub_pos.mpr (Ps M))]

theorem lower (hs : small M) :
    1 - quota M + near M * (quota M * rate (far M)) < target M := by
  have hh := (mul_lt_mul_of_pos_left (price M hs) (np M)).trans (from_third M)
  apply lt_of_lt_of_eq (add_lt_add_right hh (1 - quota M))
  have hd := sub_pos.mpr (RootFee.ze M)
  rw [quota,target]
  field_simp
  ring

end SPR.N9.SecantCap
end
