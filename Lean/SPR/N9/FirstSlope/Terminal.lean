import SPR.N9.FirstSlope.Peak
import SPR.N9.ThirdFloor.Physical

/-!
# The full price at the third true odd root

A spacing payment from the even width protects the estimate when
both distances z − s and z − c become small.
-/

noncomputable section
namespace SPR.N9.FirstSlope
open Pencil Split Chord9.Free FifthGain
open Pencil.Middle (inverseMax inv_pos)

variable (M : Face)

/-- No denominator at the high root is weakened to z − c. -/
theorem loss_bound :
    (1 - inverseMax M) * h M <
      P M * (R M / k M + (s M - c M) / (k M - c M)) := by
  have hk := RiseData.kp M
  have hc := sub_pos.mpr (((RiseData.cs M).trans (sz M)).trans (zk M))
  apply lt_trans (loss M)
  apply mul_lt_mul_of_pos_left _ (P_pos M)
  rw [bill]
  field_simp
  linarith only [mul_pos (sub_pos.mpr ((rb M).trans (bR M))) hc,
    mul_pos (RootFee.rp M) (sub_pos.mpr (RiseData.cs M))]

theorem tail :
    P M * (z M - s M) < z M * (k M - z M) := by
  have ht : 0 < K M - P M - R M := by linarith only [RootFee.gap M,(E M).ik]
  have hu := mul_pos (R_pos M) ht
  linarith only [RootFee.even M,hu,mul_pos (P_pos M) (sub_pos.mpr (E M).ik),
    mul_pos (P_pos M) (sub_pos.mpr (Ps M)),
    mul_lt_mul_of_pos_left (ThirdFloor.spacing M) (RiseData.zp M)]

theorem first_factor : (z M - R M) / z M < (k M - r M) / k M := by
  rw [div_lt_div_iff₀ (RiseData.zp M) (RiseData.kp M)]
  linarith only [mul_pos (sub_pos.mpr ((rb M).trans (bR M))) (RiseData.zp M),
    mul_pos (R_pos M) (sub_pos.mpr (zk M))]

def lowRatio := (z M - s M) / (z M - c M)

theorem lp : 0 < lowRatio M :=
  div_pos (sub_pos.mpr (sz M)) (sub_pos.mpr ((RiseData.cs M).trans (sz M)))

theorem second_factor :
    (z M + P M) * lowRatio M / (z M + P M * lowRatio M) <
      (k M - s M) / (k M - c M) := by
  have hz := RiseData.zp M
  have hh := sub_pos.mpr (((RiseData.cs M).trans (sz M)).trans (zk M))
  have hn := add_pos hz (mul_pos (P_pos M) (lp M))
  have hc := sub_pos.mpr ((RiseData.cs M).trans (sz M))
  rw [div_lt_div_iff₀ hn hh,lowRatio]
  field_simp
  linarith only [mul_lt_mul_of_pos_right (tail M) (sub_pos.mpr (RiseData.cs M))]

def floor (v : ℝ) := (z M - R M) / z M * ((z M + P M) * v / (z M + P M * v))

theorem floor_lt : floor M (lowRatio M) < bill M :=
  mul_lt_mul (first_factor M) (second_factor M).le
    (div_pos (mul_pos (add_pos (RiseData.zp M) (P_pos M)) (lp M))
      (add_pos (RiseData.zp M) (mul_pos (P_pos M) (lp M))))
    (div_pos (sub_pos.mpr ((RootFee.rz M).trans (zk M))) (RiseData.kp M)).le

theorem mono {u : ℝ} (hu : 0 ≤ u) (hc : u ≤ lowRatio M) :
    floor M u ≤ floor M (lowRatio M) := by
  have hz := RiseData.zp M
  have hp := P_pos M
  apply mul_le_mul_of_nonneg_left _ (div_pos (sub_pos.mpr (R_z M)) hz).le
  rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg hz (mul_nonneg hp.le hu))
    (add_pos hz (mul_pos hp (lp M)))]
  linarith only [mul_le_mul_of_nonneg_left hc (mul_pos (add_pos hz hp) hz).le]

end SPR.N9.FirstSlope
end
