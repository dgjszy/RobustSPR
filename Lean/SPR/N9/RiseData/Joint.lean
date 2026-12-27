import SPR.N9.FifthGain.PeakActual
import SPR.N9.RiseData.Floor
import SPR.N9.RiseData.LowRate

/-!
# The lower bound on the joint slope at the actual peak

The exact mixed slope dominates the linear term plus the product
of the two distances to the second chord. Use the smaller fixed
distances only after this comparison.
-/

noncomputable section
namespace SPR.N9.RiseData
open Pencil Pencil.Middle Split Chord9.Free FifthGain PeakPrice

variable (M : Face)

def shift := b M / z M

theorem shift_pos : 0 < shift M := div_pos (b_pos M) (zp M)
theorem shift_lt : shift M < 1 := (div_lt_one (zp M)).mpr (bz M)

variable {M} (q : Secant.Peak M)

def joint := Chord9.joint q - shift M

theorem shift_prod : shift M * q.x < 1 :=
  Secant.Low.prod q.xp (unit q).le (shift_lt M)

theorem joint_prod : Chord9.joint q * q.x < 1 :=
  sub_pos.mp ((joint_good q).before q.gap)

theorem joint_small : joint q * q.x < 1 := by
  unfold joint
  linarith only [joint_prod q,mul_pos (shift_pos M) q.xp]

theorem joint_bound (ht : lifted M) :
    delta M + fraction M / (1 + P M / z M) * (1 - P M / z M * q.x) *
      (1 - P M / z M * (z M / I M)) ≤ joint q := by
  have hp := div_pos (P_pos M) (zp M)
  have hj : Chord9.second M < P M / z M := Chord9.second_below M
  have hx := sub_le_sub_left (mul_le_mul_of_nonneg_right hj.le q.xp.le) 1
  have hy := sub_le_sub_left (mul_le_mul hj.le (y_lt (M := M)).le
    (Secant.pp M _).le hp.le) 1
  have hu : 0 < 1 - P M / z M * (z M / I M) := sub_pos.mpr (Secant.Low.prod (div_pos (zp M) (ip M))
    ((div_lt_one (ip M)).mpr (zI M)).le (Secant.low M).pi)
  have he := mul_le_mul (first_rate M ht).le hx (wx q).le (Chord9.left_good M).pos.le
  have hh := mul_le_mul he hy hu.le
    (mul_pos (Chord9.left_good M).pos ((Chord9.right_good M).before q.gap)).le
  have hg := mix_cost q.xp q.gap (Chord9.left_good M) (Chord9.right_good M)
  unfold joint shift Chord9.joint
  linarith only [second_rate M,hh,hg]

end SPR.N9.RiseData
end
