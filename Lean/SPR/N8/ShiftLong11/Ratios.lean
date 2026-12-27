import SPR.N8.ShiftLong11.Terms
import SPR.N8.ShiftLong11.Price

/-!
# Substitution of the shifted distance and the seventh price bound
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Tilt

variable {R : Frame} (D : Tilt R)
include D

theorem common_eq : R.common = 16 * (R.C + R.w * R.m) * R.δ / R.wideV := by
  rw [Frame.common, div_eq_div_iff D.charge_pos.ne' D.wideV_pos.ne',
    Frame.wideV, Frame.charge, Frame.surplus]
  have hd := D.H.δp
  have hh := sub_pos.mpr D.H.vq
  field_simp
  have he := congrArg (· * R.v * R.wideZ) D.q_distance
  linarith only [he]

theorem wide_eq :
    R.surplus / (13 / 16 * R.base * (R.C + R.m)) * (R.Q / (R.Q + R.E)) =
      R.U₀ * R.wideX / R.wideY := by
  have h : 1 / R.base = _ := D.H.base_eq
  rw [D.fraction_Q, Frame.wideX, Frame.wideY, Frame.surplus]
  simp only [one_div] at h
  simp only [div_eq_mul_inv, mul_inv_rev, h]
  rw [← D.H.C_U]
  ring

theorem wide_position : R.n - R.h ≤ R.U₀ * R.wideX / R.wideY * (R.h - R.v) := by
  have hh := D.test.Zpos D.H (D.x_positive (by norm_num) (D.long_cover D.long_interval))
  have h := D.test.raised_second D.H (by norm_num : (0 : ℝ)<13 / 16)
    (D.read_y D.long_loss) hh D.long_shift
  rw [D.wide_eq, show R.E - R.g = R.h - R.v by unfold Frame.E Frame.g;ring,
    div_lt_iff₀ (sub_pos.mpr D.H.vh)] at h
  exact h.le

theorem wide_ratio : 0 < R.U₀ * R.wideX / R.wideY :=
  pos_of_mul_pos_left (D.H.gp.trans_le D.wide_position) (sub_pos.mpr D.H.vh).le

end Tilt

end
end SPR.N8.Tail33
