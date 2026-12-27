import SPR.N9.LowWindow.Map

/-!
# The normalized ordinary-width restrictions

These are used at different times in the enclosure but with the same
true roots and the same charged fee.
-/

noncomputable section
namespace SPR.N9.LowWindow

structure Width (v : Chart) : Prop where
  even : v.P * v.R < v.δ * v.N
  odd : 1 + v.e - v.η < v.I
  space : 1 + v.N < v.k
  excess : v.I + (v.η - v.R) / v.R < v.F
  first : 1 + (v.e - v.R) + (1 - v.P) / 2 < v.F
  second : 1 + 2 * (v.e - v.R) + (1 - v.P) / 4 < v.F
  close : (v.e - v.η) * (v.k - 1 + (v.I - v.e)) < (v.I - 1) * (v.k - 1)

open Pencil Split Chord9.Free FifthGain
open Pencil.Middle (inverseMax inv_pos)

variable (M : Face)

theorem width : Width (chart M) where
  even := by
    have hz := RiseData.zp M
    rw [mass]
    change P M / z M * (R M / z M) <
      (1 - P M / z M - R M / z M) * ((K M - P M - R M) / z M)
    rw [one_sub_div hz.ne',← sub_div,div_mul_div_comm,div_mul_div_comm,
      div_lt_div_iff_of_pos_right (mul_pos hz hz)]
    exact RootFee.even M
  odd := by
    have hz := RiseData.zp M
    change 1 + e M / z M - η M / z M < I M / z M
    field_simp
    linarith only [odd_cap M,ig M]
  space := by
    have hz := RiseData.zp M
    rw [mass]
    change 1 + (K M - P M - R M) / z M < k M / z M
    field_simp
    linarith only [ThirdFloor.spacing M]
  excess := by
    have hz := RiseData.zp M
    change I M / z M + (η M / z M - R M / z M) / (R M / z M) <
      EarlyCharge.fee M / z M
    rw [← sub_div,div_div_div_cancel_right₀ hz.ne',← lt_sub_iff_add_lt',← sub_div,
      div_lt_div_iff₀ (R_pos M) hz]
    have ht := EarlyCharge.excess M
    rw [← lt_sub_iff_add_lt',div_lt_iff₀ (R_pos M)] at ht
    linarith only [ht]
  first := by
    have hz := RiseData.zp M
    change 1 + (e M / z M - R M / z M) + (1 - P M / z M) / 2 <
      EarlyCharge.fee M / z M
    field_simp
    linarith only [EarlyCharge.cut₁ M]
  second := by
    have hz := RiseData.zp M
    change 1 + 2 * (e M / z M - R M / z M) + (1 - P M / z M) / 4 <
      EarlyCharge.fee M / z M
    field_simp
    linarith only [EarlyCharge.cut₂ M]
  close := by
    have hv := sub_pos.mpr (ig M)
    have hx := sub_pos.mpr (odd_cap M)
    have hy := sub_pos.mpr ((zI M).trans (H M).ik)
    have hz := RiseData.zp M
    change (e M / z M - η M / z M) * (k M / z M - 1 + (I M / z M - e M / z M)) <
      (I M / z M - 1) * (k M / z M - 1)
    field_simp
    linarith only [RiseData.raw_odd M,mul_pos hv hx,mul_pos hv hy]

end SPR.N9.LowWindow
end
