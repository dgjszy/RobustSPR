import SPR.N8.Fourth.Difference

/-!
# Bounding the first parameter by comparing all four secants
-/

namespace SPR.N8.Fourth

open Polynomial

noncomputable section

namespace Window

variable (F : Window)

theorem left_le : left F.U F.V F.A ≤ left F.U F.V F.B := by
  have := F.up
  have := F.vp
  have := F.bp
  have := F.ap
  unfold left
  gcongr <;> exact F.ba.le

theorem right_le : right F.U F.V 1 ≤ left F.U F.V F.B := by
  have hh : F.V+F.B < 1-F.U := by linarith only [F.tri]
  have hk : F.U+F.B < 1-F.V := by linarith only [F.tri]
  have := F.bp
  have := F.up
  have := F.vp
  have := sub_pos.mpr F.ut
  unfold left right
  rw [mul_comm (F.U+F.B)]
  gcongr

theorem t_bound : F.t < 2 := by
  by_contra! h
  have ht := mul_le_mul_of_nonneg_right h F.vp.le
  rw [F.tv] at ht
  have h₁ : 3*F.U ≤ F.U+F.B := by linarith only [ht,F.uv]
  have h₂ : 3*F.V ≤ F.V+F.B := by linarith only [ht]
  have hp := F.up
  have hq := F.vp
  have hb := F.bp
  have hl : left F.U F.V F.B ≤ 1/9 := by
    rw [left,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul h₁ h₂ (by positivity) (by positivity)]
  have hr : 0 < right F.U F.V F.D :=
    div_pos (mul_pos hp hq) (mul_pos (sub_pos.mpr F.ud) (sub_pos.mpr F.vd))
  linarith only [F.diff,F.left_le,F.right_le,hl,hr]

end Window

end
end SPR.N8.Fourth
