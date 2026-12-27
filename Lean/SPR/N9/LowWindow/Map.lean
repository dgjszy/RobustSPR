import SPR.N9.LowWindow.Chart

/-!
# Physical chart of the surviving regular word

All coordinates use the very same Face. In particular μ is the
extremal reading, not a new optimization variable.
-/

noncomputable section
namespace SPR.N9.LowWindow
open Pencil Split Chord9.Free FifthGain
open Pencil.Middle (inverseMax inv_pos)

variable (M : Face)

theorem scaled_fee : I M < EarlyCharge.fee M :=
  lt_trans (lt_add_of_pos_right _ (div_pos (mul_pos (RiseData.zp M)
    (sub_pos.mpr (Rη M))) (R_pos M))) (EarlyCharge.excess M)

/-- Dimensionless data, dividing by the second true lower even root. -/
def chart : Chart where
  r := r M / z M
  R := R M / z M
  c := c M / z M
  η := η M / z M
  e := e M / z M
  P := P M / z M
  s := s M / z M
  L := l M / z M
  I := I M / z M
  h := h M / z M
  K := K M / z M
  k := k M / z M
  μ := inverseMax M
  F := EarlyCharge.fee M / z M
  rp := div_pos (RootFee.rp M) (RiseData.zp M)
  rR := div_lt_div_of_pos_right ((rb M).trans (bR M)) (RiseData.zp M)
  Rc := div_lt_div_of_pos_right (R_c M) (RiseData.zp M)
  cP := div_lt_div_of_pos_right (cP M) (RiseData.zp M)
  Rη := div_lt_div_of_pos_right (Rη M) (RiseData.zp M)
  ηe := div_lt_div_of_pos_right (ηe M) (RiseData.zp M)
  eP := div_lt_div_of_pos_right (eP M) (RiseData.zp M)
  Ps := div_lt_div_of_pos_right (Ps M) (RiseData.zp M)
  su := (div_lt_one (RiseData.zp M)).mpr (sz M)
  oneL := (one_lt_div (RiseData.zp M)).mpr (zl M)
  oneI := (one_lt_div (RiseData.zp M)).mpr (zI M)
  Lh := div_lt_div_of_pos_right (lh M) (RiseData.zp M)
  LK := div_lt_div_of_pos_right (lk M) (RiseData.zp M)
  Ih := div_lt_div_of_pos_right (Secant.hw M) (RiseData.zp M)
  IK := div_lt_div_of_pos_right (RiseData.IK M) (RiseData.zp M)
  hk := div_lt_div_of_pos_right (ThirdFloor.before M) (RiseData.zp M)
  total := by
    rw [← add_div,div_lt_one (RiseData.zp M),add_comm]
    exact total M
  floor := ThirdFloor.forced M
  paid := div_lt_div_of_pos_right (scaled_fee M) (RiseData.zp M)

theorem share : (chart M).U = EarlyCharge.U M := by
  change (c M / z M - R M / z M) / (P M / z M - R M / z M) = _
  rw [← sub_div,← sub_div,div_div_div_cancel_right₀ (RiseData.zp M).ne']
  rfl

theorem bill : (chart M).B = EarlyCharge.bill M := by
  have hz := RiseData.zp M
  have hr := sub_pos.mpr ((EarlyCharge.below M).trans (lh M))
  change EarlyCharge.fee M / z M * (inverseMax M * (l M / z M - R M / z M)) /
    (h M / z M - R M / z M) = _
  rw [← sub_div,← sub_div,EarlyCharge.bill]
  field_simp

theorem target : (chart M).t = SecantCap.target M := by
  change (s M / z M - e M / z M) / (1 - e M / z M) = _
  rw [← sub_div,one_sub_div (RiseData.zp M).ne',div_div_div_cancel_right₀ (RiseData.zp M).ne']
  rfl

theorem weak : (chart M).W = SecantCap.share M := by
  change (c M / z M - r M / z M) / (1 - r M / z M) = _
  rw [← sub_div,one_sub_div (RiseData.zp M).ne',div_div_div_cancel_right₀ (RiseData.zp M).ne']
  rfl

theorem mass : (chart M).N = (K M - P M - R M) / z M := by
  rw [sub_div,sub_div]
  rfl

theorem energy : (chart M).C = PeakReserve.gap M / (z M)^2 := by
  change (h M / z M - l M / z M) * (h M / z M - I M / z M) = _
  rw [← sub_div,← sub_div,div_mul_div_comm,← sq]
  rfl

theorem late : (chart M).D = highResidue M / (z M)^2 := by
  change (h M / z M - l M / z M) * (K M / z M - l M / z M) = _
  rw [← sub_div,← sub_div,div_mul_div_comm,← sq]
  rfl

end SPR.N9.LowWindow
end
