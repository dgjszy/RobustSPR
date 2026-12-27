import SPR.N9.ThirdFloor.Fifth
import SPR.N9.ThirdFloor.Slope

/-!
# Physical costs that survive the scale change

We use the actual upper odd root e in both the fixed and moving
quotients, and retain all terms needed when the first node is zero.
-/

noncomputable section
namespace SPR.N9.ThirdFloor
open Pencil Split Chord9.Free FifthGain
open Pencil.Middle (inverseMax inv_pos)

variable (M : Face)

theorem allowance :
    inverseMax M * η M * EarlyCharge.U M * (z M - R M) < R M * (h M - R M) := by
  have hi := EarlyCharge.principal M
  have ht := EarlyCharge.second_share M
  have hz := RiseData.zp M
  have hr := R_pos M
  have he := hr.trans (Rη M)
  have hs := RootFee.sp M
  have hv := sub_pos.mpr ((E M).rs.trans ((Pz M).trans ((zl M).trans (lh M))))
  have hm := mul_pos (mul_pos (inv_pos M) he) (EarlyCharge.up M)
  have hp := sub_pos.mpr (EarlyCharge.below M)
  rw [EarlyCharge.bill,EarlyCharge.fee] at ht
  field_simp at ht
  apply lt_of_mul_lt_mul_left _ hs.le
  linarith only [ht,mul_pos (mul_pos hs (RootFee.rp M)) hv,
    mul_pos (mul_pos hm hp) (sub_pos.mpr (((sz M).trans (zI M)).trans hi)),
    mul_pos (mul_pos hm hs) (sub_pos.mpr (zl M))]

theorem fixed_cut :
    (z M - P M) * (z M - R M - inverseMax M * z M) <
      inverseMax M * z M * (P M - R M) * (1 - EarlyCharge.U M) := by
  have hp := mul_pos (sub_pos.mpr (Pz M)) (sub_pos.mpr ((rb M).trans (bR M)))
  have hv := congrArg (fun t : ℝ => inverseMax M * z M * t) (EarlyCharge.position M)
  linarith only [fixed M,hp,hv]

theorem from_third :
    17 * inverseMax M * (z M - e M)^2 * (1 - EarlyCharge.U M) <
      12 * (h M - e M) * (s M - P M) := by
  have ht := EarlyCharge.third M
  rw [RootFee.price] at ht
  have hs := RootFee.sp M
  have hp := mul_pos (mul_pos (inv_pos M) hs) (sub_pos.mpr (RootFee.ze M))
  have hu := mul_pos hp (sub_pos.mpr (EarlyCharge.below_one M))
  apply lt_of_mul_lt_mul_left _ hs.le
  linarith only [ht,mul_pos hu (sub_pos.mpr (zl M)),
    mul_pos (mul_pos (RootFee.rp M) (sub_pos.mpr ((RootFee.le' M).trans (lh M))))
      (sub_pos.mpr (Ps M))]

theorem spacing : z M + (K M - P M - R M) < k M := by
  have ht : V M 0 * (K M / γ M) < 1 := by
    rw [FifthGain.zero]
    exact (E M).valid.reflect.small
  rw [← mul_div_assoc,div_lt_one (E M).gp] at ht
  linarith only [PeakChart.origin M,ht,gk M]

theorem remote :
    (1 - inverseMax M) * h M * (z M + (K M - P M - R M)) < z M * P M := by
  have hz := RiseData.zp M
  have hh := hz.trans ((zl M).trans (lh M))
  rcases le_total (inverseMax M) 1 with hm|hm
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (spacing M).le
      (mul_nonneg (sub_nonneg.mpr hm) hh.le)) (bound M)
  have hp : 0 < z M + (K M - P M - R M) := by
    linarith only [RootFee.gap M,show 0 < K M from (E M).kp]
  exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm) hh.le) hp.le)
    (mul_pos hz (P_pos M))

end SPR.N9.ThirdFloor
end
