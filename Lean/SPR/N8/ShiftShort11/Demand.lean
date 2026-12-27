import SPR.N8.ShiftShort11.Margin

/-!
# The adjusted readings force a strictly negative short margin
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Tilt

variable {R : Frame} (D : Tilt R)
include D

theorem short_shift (hc : R.C ≤ 4 / 5) : D.test.e ≤ 1 + R.turnZ / 14 := by
  have he : R.turnZ = 14 * R.z + R.turnF * R.D := by
    rw [Frame.turnZ, D_eq, ← D.H.C_U]
    ring
  rw [D.test_e, he]
  have h : 14 * D.ε ≤ R.turnF := D.fourteenth hc
  linarith only [D.intercept_shift, R.n_eq, mul_le_mul_of_nonneg_right h D.H.Dp.le]

theorem short_demand (hc : R.C ≤ 4 / 5) :
    R.ShiftDemand (R.turnZ / 14) R.turnA (R.turnA * R.tA) (R.turnL / 14) :=
  D.test.shift_combine D.H (D.short_add hc) (D.v_m D.Ap (D.short_cover hc))
    (D.vx D.Ap (D.short_cover hc)) (D.short_shift hc) (D.x_positive D.Ap (D.short_cover hc))
    (div_pos D.L_pos (by norm_num)) (D.read_y (D.short_loss hc))

theorem short_negative (hc : R.C ≤ 4 / 5) :
    R.shiftMargin (R.turnZ / 14) R.turnA (R.turnA * R.tA) (R.turnL / 14) < 0 :=
  D.H.necessary_shiftMargin (div_pos D.Z_pos (by norm_num)) (mul_pos D.Ap D.H.tA_pos)
    (D.short_demand hc)

end Tilt

end
end SPR.N8.Tail33
