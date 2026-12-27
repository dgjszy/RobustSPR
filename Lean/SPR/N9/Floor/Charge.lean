import SPR.N9.Floor.Shift

/-!
# The third charge decreases under the affine shift
-/
namespace SPR.N9.Floor.Source
noncomputable section
variable (S : Source)

def rate (x e : ℝ) := (x + 1 - x / e) / e

theorem rate_eq (x e : ℝ) (he : 0 < e) :
    rate x e = 1 - (e - 1) / e * ((e - x) / e) := by
  unfold rate
  field_simp
  ring

theorem cheaper : rate (S.Y S.X) (S.Y S.E) < rate S.X S.E := by
  have he := one_pos.trans S.E1
  have hz := sub_pos.mpr (S.z1.trans S.E1)
  have hs := S.sp
  rw [rate_eq _ _ (he.trans (S.ys S.E1)),rate_eq _ _ he, sub_lt_sub_iff_left,
    S.one,S.diff,Y,div_div_div_cancel_right₀ hs.ne',div_div_div_cancel_right₀ hs.ne']
  have h := sub_lt_self S.E S.zp
  exact mul_lt_mul (div_lt_div_of_pos_left (sub_pos.mpr S.E1) hz h)
    (div_lt_div_of_pos_left (sub_pos.mpr S.XE) hz h).le
    (div_pos (sub_pos.mpr S.XE) he) (div_pos (sub_pos.mpr S.E1) hz).le

theorem third_short :
    (S.U - S.H)^2 * (S.E - S.U) * rate S.X S.E <
      (S.C - S.U) * (S.U - S.D) * (S.U - S.Z) := by
  have hu := one_pos.trans S.U1
  have he := one_pos.trans S.E1
  have hz := sub_pos.mpr (S.z1.trans S.U1)
  have hd := sub_pos.mpr (S.D1.trans S.U1)
  have hc := sub_pos.mpr S.UC
  have ht := mul_lt_mul_of_pos_left (sub_lt_self S.U S.zp)
    (mul_pos (mul_pos (mul_pos hc hd) hz) he)
  rw [rate,← mul_div_assoc,div_lt_iff₀ he]
  apply lt_of_mul_lt_mul_left _ hu.le
  linarith only [ht,S.third]

end
end SPR.N9.Floor.Source
