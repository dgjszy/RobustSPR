import SPR.N9.SixBox.Basics

/-!
# A single affine lower bound for D from the early test
-/
namespace SPR.N9.SixBox
noncomputable section

namespace Point
variable (P : Point)
def pen (H : ℝ) := P.Z / (P.Z + (1 - H * P.s) * P.x)
def reserve := P.s * P.pen (1 / 2) + (1 - 1 / P.J) * (2 - P.b)

theorem hmul : P.H * P.s < 1 :=
  mul_lt_one_of_nonneg_of_lt_one_right P.h1.le P.sp.le P.s1
theorem bmul : P.B * P.s < 1 :=
  mul_lt_one_of_nonneg_of_lt_one_right P.b1.le P.sp.le P.s1
theorem small : 1 / 2 * P.s < 1 :=
  (mul_lt_mul_of_pos_right P.half P.sp).trans P.hmul

theorem pay_first :
    (1 - P.H) * P.pen P.H ≤ 1 / 2 * P.pen (1 / 2) := by
  have h₁ := add_pos P.zp (mul_pos (sub_pos.mpr P.hmul) P.xp)
  have h₂ := add_pos P.zp (mul_pos (sub_pos.mpr P.small) P.xp)
  rw [pen,pen,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ h₁ h₂]
  linarith only [mul_pos (mul_pos (sub_pos.mpr P.half) P.zp)
    (add_pos P.zp (mul_pos (sub_pos.mpr P.s1) P.xp))]

theorem pay_last :
    (1 - P.H) * (1 / P.H - P.b) ≤ 1 / 2 * (2 - P.b) := by
  have he := one_div_lt_one_div_of_lt (by norm_num) P.half
  rw [one_div_one_div] at he
  exact mul_le_mul (by linarith only [P.half]) (sub_le_sub_right he.le _)
    (sub_pos.mpr (P.a1.trans ((one_lt_div P.hp).mpr P.h1))).le (by norm_num)

variable (w : P.Tests)
include w

theorem margin : 0 < 1 - 1 / P.J :=
  sub_pos.mpr ((div_lt_one (zero_lt_one.trans w.surplus)).mpr w.surplus)
theorem reserve_pos : 0 < P.reserve :=
  add_pos (mul_pos P.sp (div_pos P.zp (add_pos P.zp
    (mul_pos (sub_pos.mpr P.small) P.xp))))
    (mul_pos (P.margin w) (by linarith only [P.a1]))

theorem allowance :
    (1 - P.D) * (1 - P.B * P.s) < (P.D - P.B) * (1 / 2 * P.reserve) := by
  have h := w.early
  rw [← mul_div_assoc,lt_div_iff₀ (sub_pos.mpr P.bmul)] at h
  have he := mul_le_mul_of_nonneg_left P.pay_first P.sp.le
  have ht := mul_le_mul_of_nonneg_left P.pay_last (P.margin w).le
  unfold reserve
  unfold pen at he ⊢
  linarith only [h,mul_le_mul_of_nonneg_left he (sub_pos.mpr P.bd).le,
    mul_le_mul_of_nonneg_left ht (sub_pos.mpr P.bd).le]
end Point

end
end SPR.N9.SixBox
