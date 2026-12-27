import SPR.N9.Floor.Shift

/-!
# Dropping the two small factors at the second contact
-/
namespace SPR.N9.Floor.Source
noncomputable section
variable (S : Source)

theorem second_short :
    (S.b - 1) * (S.b - S.X) * (S.b - S.H) <
      (S.b - S.C) * (S.b - S.D) * (S.b - S.Z) := by
  have hb := one_pos.trans S.b1
  have hh := sub_pos.mpr (S.h1.trans S.b1)
  have hz := sub_pos.mpr (S.z1.trans S.b1)
  have hd := sub_pos.mpr (S.D1.trans S.b1)
  have hc := sub_pos.mpr S.Cb
  have ha := mul_lt_mul (sub_lt_self S.b S.zp)
    (sub_lt_sub_left S.hB S.b).le (sub_pos.mpr (S.B1.trans S.b1)) hb.le
  have ht := mul_lt_mul_of_pos_left ha (mul_pos (mul_pos hc hd) hz)
  apply lt_of_mul_lt_mul_right _ (mul_pos hb hh).le
  linarith only [ht,S.second]

theorem bound_second :
    (S.Y S.b - 1) * (S.Y S.b - S.Y S.X) * (S.Y S.b - S.Y S.H) <
      (S.Y S.b - S.Y S.C) * (S.Y S.b - 1 + (1 - S.Y S.H)^2) * S.Y S.b := by
  have h : S.Y S.b - S.Y S.D < S.Y S.b - 1 + (1 - S.Y S.H)^2 := by
    have h₁ := S.lowD
    unfold low at h₁
    linarith only [h₁]
  refine lt_trans ?_ (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left h (sub_pos.mpr (S.inc S.Cb))) (S.pos (S.z1.trans S.b1)))
  have hs := S.sp
  rw [S.one,S.diff,S.diff,S.diff,S.diff,Y]
  field_simp
  exact S.second_short

end
end SPR.N9.Floor.Source
