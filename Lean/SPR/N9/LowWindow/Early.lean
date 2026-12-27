import SPR.N9.LowWindow.Map

/-!
# The first three normalized readings

The two tests of the second root share preserve the first contact
even when it is at zero. The third retains both low differences.
-/

noncomputable section
namespace SPR.N9.LowWindow

/-- Common first-row and second-row payment and opposite third-row test. -/
structure Early (v : Chart) : Prop where
  minShare : 1 / 50 < v.R + v.U
  first : v.m * v.c * v.R < v.r * v.s
  short : v.m * v.c + v.B * v.U < v.s
  line : v.B * v.U * (1 + v.P + (v.B - 1) * v.R) < v.s
  third : v.θ * v.s * (1 - v.e) * (v.L - v.e) * (1 - v.U) <
    (v.s - v.r) * (v.h - v.e) * (v.s - v.P)

open Pencil Split Chord9.Free FifthGain
open Pencil.Middle (inverseMax inv_pos)

variable (M : Face)

theorem tangent :
    EarlyCharge.bill M * EarlyCharge.U M *
      (z M + P M + (EarlyCharge.bill M - 1) * R M) < s M := by
  have hv := EarlyCharge.line M 0 (by
    rw [mul_zero,sub_zero]
    exact (add_pos (RootFee.sp M) (mul_pos (EarlyCharge.bill_pos M) (R_pos M))).le)
  have hb := mul_pos (EarlyCharge.bill_pos M) (EarlyCharge.up M)
  apply lt_of_mul_lt_mul_right _ (RootFee.sp M).le
  linarith only [hv,mul_pos (mul_pos hb (mul_pos (EarlyCharge.bill_pos M) (R_pos M)))
    (sub_pos.mpr (sz M))]

theorem early : Early (chart M) where
  minShare := by
    rw [share]
    exact SecantCap.normalized M
  first := by
    rw [Chart.m,bill]
    have hz := RiseData.zp M
    change min 1 (EarlyCharge.bill M) * (c M / z M) * (R M / z M) <
      r M / z M * (s M / z M)
    field_simp
    linarith only [EarlyCharge.capped M]
  short := by
    rw [Chart.m,bill,share]
    have hz := RiseData.zp M
    change min 1 (EarlyCharge.bill M) * (c M / z M) +
      EarlyCharge.bill M * EarlyCharge.U M < s M / z M
    field_simp
    linarith only [EarlyCharge.truncated M]
  line := by
    rw [bill,share]
    have hz := RiseData.zp M
    change EarlyCharge.bill M * EarlyCharge.U M *
      (1 + P M / z M + (EarlyCharge.bill M - 1) * (R M / z M)) < s M / z M
    field_simp
    linarith only [tangent M]
  third := by
    rw [share]
    have hz := RiseData.zp M
    change RootFee.price M * (s M / z M) * (1 - e M / z M) *
      (l M / z M - e M / z M) * (1 - EarlyCharge.U M) <
      (s M / z M - r M / z M) * (h M / z M - e M / z M) * (s M / z M - P M / z M)
    field_simp
    linarith only [EarlyCharge.third M]

end SPR.N9.LowWindow
end
