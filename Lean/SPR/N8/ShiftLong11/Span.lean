import SPR.N8.ShiftShort11.Exclude
import SPR.N8.Position12.Secant

/-!
# An upper bound on the intercept surplus in the long interval
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Frame

variable (R : Frame)

def wideZ := 16 * R.z + 8 * R.m + R.n * R.w * (1 - R.U₀)
def surplus := R.wideZ / 16
def charge := R.C + R.m + R.v * R.surplus / (R.q - R.v)
def common := R.δ / R.charge
def poleRatio (t : ℝ) := R.j * (R.l - t) / (R.l * (R.j - t))

end Frame

namespace Tilt

variable {R : Frame} (D : Tilt R)
include D

theorem wideZ_pos : 0 < R.wideZ :=
  add_pos (add_pos (mul_pos (by norm_num) D.H.zp) (mul_pos (by norm_num) D.H.mp))
    (mul_pos (mul_pos D.H.np D.H.wp) (sub_pos.mpr D.H.U1))

theorem surplus_pos : 0 < R.surplus := div_pos D.wideZ_pos (by norm_num)

theorem D_product : R.D = R.C * (1 - R.U₀) := by rw [D_eq, mul_sub, mul_one, D.H.C_U]

theorem long_growth : 16 * D.ε * R.D ≤ R.n * R.w * (1 - R.U₀) := by
  rw [D.D_product, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sub_pos.mpr D.H.U1).le
  linarith only [mul_le_mul_of_nonneg_right D.sixteenth D.H.wp.le,
    congrArg (D.ε * ·) D.wq, mul_pos D.ep D.H.wp]

theorem long_shift : D.test.Z ≤ R.surplus := by
  have hv := D.v_m (by norm_num) (D.long_cover D.long_interval)
  rw [Test.Z, D.test_e, Frame.surplus, Frame.wideZ]
  have hm : R.m = 1 - R.v := rfl
  linarith only [hv, hm, R.n_eq, D.long_growth, D.intercept_shift]

theorem surplus_lt : R.surplus < R.q - R.v := by
  have hc : R.n < 16 * R.C := by linarith only [D.long_interval, D.n2]
  have hh : R.n * R.w * (1 - R.U₀) < 16 * R.D := by
    rw [D.D_product, ← mul_assoc]
    exact mul_lt_mul_of_pos_right ((mul_lt_of_lt_one_right D.H.np D.H.w1).trans hc)
      (sub_pos.mpr D.H.U1)
  rw [Frame.surplus, Frame.wideZ]
  have hd : R.D = R.δ - R.n := rfl
  have hm : R.m = 1 - R.v := rfl
  linarith only [hh, hd, hm, D.H.mp, R.n_eq, D.H.dq]

end Tilt

end
end SPR.N8.Tail33
