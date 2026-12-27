import SPR.N8.Fourth.Slopes

/-!
# Controlling the unbounded half-width ratio with the early derivative
-/

namespace SPR.N8.Fourth

open Polynomial

noncomputable section

namespace Window

variable (F : Window)

theorem rv : F.r * F.V < F.a * F.V := by
  apply mul_lt_mul_of_pos_right _ F.vp
  unfold a
  exact lt_mul_of_one_lt_left F.rp F.ko

theorem r_bound : F.r < 10 := by
  by_contra! hr
  have h₁ := mul_le_mul_of_nonneg_right hr F.vp.le
  have h₂ : 10*F.V < F.C := (h₁.trans_lt F.rv).trans (F.basic.trans F.ac)
  have h₃ : 10*F.V < 1 := (h₁.trans_lt F.rv).trans F.tight
  have hd : debt F.U < 1/9 := by
    rw [debt,div_lt_div_iff₀ (sub_pos.mpr F.ut) (by norm_num)]
    linarith only [h₃,F.uv]
  have hp : 10/11 ≤ plus F.r := by
    rw [plus,div_le_div_iff₀ (by norm_num) (add_pos one_pos F.rp)]
    linarith only [hr]
  have hq : F.U*(4/(F.C+F.U)) < 4/11 := by
    rw [← mul_div_assoc,div_lt_div_iff₀ (add_pos F.cp F.up) (by norm_num)]
    linarith only [h₂,F.uv]
  have hu : debt F.U ≤ F.U/(F.D-F.U) := by
    exact div_le_div_of_nonneg_left F.up.le (sub_pos.mpr F.ud) (sub_le_sub_right F.dt.le _)
  have he := (F.below F.up F.ud).trans_le (mul_le_mul_of_nonneg_left F.small F.up.le)
  rw [plus_of F.rp F.bp F.rb] at hp
  have hh : 2*F.U/(F.U+F.B) = 2*(F.U/(F.U+F.B)) := mul_div_assoc _ _ _
  rw [hh] at he
  linarith only [he,hp,hq,hd,hu]

end Window

end
end SPR.N8.Fourth
