import SPR.N9.Floor.Shift

/-!
# Inverse distances and high-root charge in the zero chart
-/
namespace SPR.N9.Floor.Source
noncomputable section
variable (S : Source)

theorem bound_inv : 1 / S.Y S.X - 1 / S.Y S.E < 1 / S.Y S.H - 1 := by
  have hx := one_pos.trans S.X1
  have he := one_pos.trans S.E1
  have hX := hx.trans (S.ys S.X1)
  have hE := he.trans (S.ys S.E1)
  have hH := S.pos S.zh
  have hs := S.sp
  have hb := S.Bp
  have h := S.inv
  field_simp at h
  have h₁ := mul_lt_mul_of_pos_left (S.yh.trans S.hB) (sub_pos.mpr S.XE)
  have h₂ := mul_lt_mul (sub_lt_sub_left S.hB 1)
    (mul_le_mul (S.ys S.X1).le (S.ys S.E1).le he.le hX.le) (mul_pos hx he)
    (sub_pos.mpr S.h1).le
  have ht : (S.E - S.X) * S.Y S.H < (1 - S.H) * (S.Y S.X * S.Y S.E) := by
    linarith only [h,h₁,h₂]
  have h₃ : 1 - S.Y S.H = (1 - S.H) / S.scale := by
    simpa only [S.y1] using S.diff 1 S.H
  have h₄ : (S.Y S.E - S.Y S.X) * S.Y S.H <
      (1 - S.Y S.H) * (S.Y S.X * S.Y S.E) := by
    rw [S.diff,h₃]
    field_simp
    simpa only [mul_assoc] using ht
  field_simp
  linarith only [h₄]

theorem bound_price :
    S.Y S.H * (1 / (S.Y S.E - S.Y S.H) +
      (S.Y S.C - S.Y S.X) / ((S.Y S.X - S.Y S.H) * (S.Y S.C - S.Y S.H))) < 1 := by
  have hs := S.sp
  have h₁ := S.B1.trans S.E1
  have h₂ := S.B1.trans S.X1
  have h₃ := sub_pos.mpr (S.h1.trans S.C1)
  have h₄ := one_div_le_one_div_of_le (sub_pos.mpr h₁) (sub_le_sub_left S.hB.le S.E)
  have h₅ := div_le_div_of_nonneg_left (sub_pos.mpr (S.XU.trans S.UC)).le
    (mul_pos (sub_pos.mpr h₂) h₃)
    (mul_le_mul_of_nonneg_right (sub_le_sub_left S.hB.le S.X) h₃.le)
  have ht := (mul_le_mul_of_nonneg_left (add_le_add h₄ h₅) (sub_pos.mpr S.zh).le).trans_lt S.price
  rw [S.diff,S.diff,S.diff,S.diff,Y]
  have hx := sub_pos.mpr (S.h1.trans S.X1)
  have he := sub_pos.mpr (S.h1.trans S.E1)
  field_simp at ht ⊢
  exact ht

end
end SPR.N9.Floor.Source
