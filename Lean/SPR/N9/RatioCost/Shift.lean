import SPR.N9.RatioCost.Debt
import SPR.N9.Floor.Charge

/-!
# The affine transport preserves the secant exactly
-/
namespace SPR.N9.RatioCost
noncomputable section

/-- Common change of units. Positive and negative coordinates are kept separate. -/
structure Shift where
  Z : ℝ
  zp : 0 < Z
  z1 : Z < 1

namespace Shift
variable (S : Shift)
def w := 1 - S.Z
def Y (t : ℝ) := (t - S.Z) / S.w
def N (t : ℝ) := (t + S.Z) / S.w

theorem wp : 0 < S.w := sub_pos.mpr S.z1
theorem one : S.Y 1 = 1 := div_self S.wp.ne'
theorem zero : S.Y S.Z = 0 := by rw [Y,sub_self,zero_div]
theorem inc {x y : ℝ} (h : x < y) : S.Y x < S.Y y :=
  div_lt_div_of_pos_right (sub_lt_sub_right h _) S.wp
theorem ninc {x y : ℝ} (h : x < y) : S.N x < S.N y :=
  div_lt_div_of_pos_right (add_lt_add_left h _) S.wp
theorem diff (x y : ℝ) : S.Y x - S.Y y = (x - y) / S.w := by
  rw [Y,Y,← sub_div,sub_sub_sub_cancel_right]
theorem sum (x y : ℝ) : S.Y x + S.N y = (x + y) / S.w := by
  rw [Y,N,← add_div,sub_add_add_cancel]
theorem above (x : ℝ) : S.Y x - 1 = (x - 1) / S.w := by
  simpa only [S.one] using S.diff x 1
theorem below (x : ℝ) : 1 - S.Y x = (1 - x) / S.w := by
  simpa only [S.one] using S.diff 1 x
theorem add (x : ℝ) : 1 + S.N x = (1 + x) / S.w := by
  simpa only [S.one] using S.sum 1 x

theorem debt_shift (B H δ x : ℝ) :
    debt (S.Y B) (S.Y H) (S.N δ) (S.Y x) = S.N (debt B H δ x) := by
  rw [debt,S.sum,S.above,S.diff,S.diff,Y,N,debt]
  rw [div_pow,div_mul_div_comm,div_mul_div_comm,div_div_div_comm]
  have hw := S.wp
  field_simp
  ring

theorem fee_shift (B H δ X E V : ℝ) :
    fee (S.Y B) (S.Y H) (S.N δ) (S.Y X) (S.Y E) (S.Y V) =
      fee B H δ X E V / S.w := by
  rw [fee,S.debt_shift,S.debt_shift,S.diff,S.diff,add_comm (_ : ℝ) (S.Y V),S.sum,
    N,N,← sub_div,add_sub_add_right_eq_sub,fee]
  have hw := S.wp
  rw [div_mul_div_comm,div_div_div_comm]
  field_simp
  ring
end Shift

end
end SPR.N9.RatioCost
