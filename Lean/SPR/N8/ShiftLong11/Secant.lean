import SPR.N8.ShiftLong11.Span

/-!
# Lower bound on the common far - pole factor
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Tilt

variable {R : Frame} (D : Tilt R)
include D

theorem long_secant : (R.p - R.v) * (R.q - R.v) < D.test.Z * (R.l - R.v) := by
  have hp : D.test.J R.p < D.test.e - R.p := D.trial_p
  have hq : D.test.e - R.q < D.test.J R.q := D.trial_q
  have ha := D.test.far_chord D.H
  rw [show D.test.L = R.l from rfl] at ha
  have hb := mul_lt_mul_of_pos_left hp (mul_pos (sub_pos.mpr D.H.vq) (sub_pos.mpr D.H.pl))
  have hc := mul_lt_mul_of_pos_left hq (mul_pos (sub_pos.mpr D.H.vp') (sub_pos.mpr D.H.ql))
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr D.H.pq).le
  unfold Test.Z Test.V
  linarith only [ha, hb, hc]

theorem charge_pos : 0 < R.charge :=
  add_pos (add_pos D.H.Cp D.H.mp) (div_pos (mul_pos D.H.vp D.surplus_pos)
    (sub_pos.mpr D.H.vq))

theorem charge_lt : R.v * R.surplus / (R.q - R.v) < R.v := by
  rw [div_lt_iff₀ (sub_pos.mpr D.H.vq)]
  exact mul_lt_mul_of_pos_left D.surplus_lt D.H.vp

theorem common_gt : 1 < R.common := by
  rw [Frame.common, one_lt_div D.charge_pos, Frame.charge, Frame.m]
  linarith only [D.charge_lt, R.δ_eq]

theorem common_pos : 0 < R.common := one_pos.trans D.common_gt

theorem pole_p : R.common < R.p * (R.l - R.v) / (R.l * (R.p - R.v)) := by
  let x := R.v * R.surplus / (R.q - R.v)
  have hx : 0 < x := div_pos (mul_pos D.H.vp D.surplus_pos) (sub_pos.mpr D.H.vq)
  have hm : R.charge = R.δ - R.v + x := by unfold Frame.charge Frame.C Frame.m x;ring
  have he : x < R.v := D.charge_lt
  have hv := add_pos (sub_pos.mpr D.H.vp') hx
  have ha : R.common < R.p / (R.p - R.v + x) := by
    rw [Frame.common, div_lt_div_iff₀ D.charge_pos hv, hm]
    linarith only [mul_pos (sub_pos.mpr D.H.pδ) (sub_pos.mpr he)]
  apply ha.trans
  rw [div_lt_div_iff₀ hv (mul_pos D.H.lp (sub_pos.mpr D.H.vp')),
    mul_assoc (a := R.p) (b := R.l - R.v)]
  apply mul_lt_mul_of_pos_left _ D.H.pp
  have hh := D.long_secant.trans_le (mul_le_mul_of_nonneg_right D.long_shift
    (sub_pos.mpr D.H.vl).le)
  have hf : x * (R.q - R.v) = R.v * R.surplus := div_mul_cancel₀ _ (sub_pos.mpr D.H.vq).ne'
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr D.H.vq).le
  linarith only [mul_lt_mul_of_pos_left hh D.H.vp, congrArg ((R.l - R.v)*·) hf]

end Tilt

end
end SPR.N8.Tail33
