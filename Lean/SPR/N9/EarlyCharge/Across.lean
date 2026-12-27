import SPR.N9.EarlyCharge.Third

/-!
# Comparing the opposing bounds at any outer share

After charging the first row at zero, the difference of the two
sides is affine in the share and strictly positive at one.
-/

noncomputable section
namespace SPR.N9.EarlyCharge
open Pencil Split Chord9.Free FifthGain
open Pencil.Middle (inverseMax inv_pos)

variable (M : Face)

def high := RootFee.price M * (z M - e M) * (l M - e M)
def low := (h M - e M) * (s M - P M)

theorem low_pos : 0 < low M :=
  mul_pos (sub_pos.mpr ((RootFee.le' M).trans (lh M))) (sub_pos.mpr (Ps M))

def residual (w : ℝ) :=
  low M * (s M ^ 2 - min 1 (bill M) * R M * (R M + (P M - R M) * w)) -
    high M * s M ^ 2 * (1 - w)

theorem positive : 0 < residual M (U M) := by
  have hp : R M + (P M - R M) * U M = c M := by linarith only [position M]
  rw [residual,hp,low,high]
  have ht := mul_lt_mul_of_pos_right (capped M) (low_pos M)
  rw [low] at ht
  linarith only [ht,mul_lt_mul_of_pos_right (third M) (RootFee.sp M)]

theorem endpoint : 0 < residual M 1 := by
  have hs := RootFee.sp M
  have hp := P_pos M
  have hr := R_pos M
  have hh : min 1 (bill M) * R M * P M < s M ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_right (min_le_left 1 (bill M)) (mul_pos hr hp).le,
      mul_lt_mul_of_pos_right (E M).rs hp,mul_lt_mul_of_pos_right (Ps M) hp,
      mul_lt_mul_of_pos_left (Ps M) hs]
  rw [residual,mul_one,add_sub_cancel,sub_self,mul_zero,sub_zero]
  exact mul_pos (low_pos M) (sub_pos.mpr hh)

/-- Replacing the unknown root share by any upper bound up to one is sound. -/
theorem test {w : ℝ} (hu : U M ≤ w) (hw : w ≤ 1) : 0 < residual M w := by
  have hv : (1 - U M) * residual M w =
      (1 - w) * residual M (U M) + (w - U M) * residual M 1 := by
    unfold residual
    ring
  have h₁ := below_one M
  apply pos_of_mul_pos_right _ (sub_pos.mpr h₁).le
  rw [hv]
  rcases lt_or_eq_of_le hw with hh|hh
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hh) (positive M))
      (mul_nonneg (sub_nonneg.mpr hu) (endpoint M).le)
  rw [hh,sub_self,zero_mul,zero_add]
  exact mul_pos (sub_pos.mpr h₁) (endpoint M)

end SPR.N9.EarlyCharge
end
