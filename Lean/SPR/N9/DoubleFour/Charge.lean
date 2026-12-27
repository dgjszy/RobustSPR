import SPR.N9.DoubleFour.Window

/-!
# Four consequences of the fourth-cell chord
-/

namespace SPR.N9.DoubleFour

noncomputable section


namespace Window
variable (F : Window)

theorem strict : 2*F.T/(1+F.T)+F.B/(1+F.B)+F.U/(1-F.U) < 1 :=
  F.charge.trans ((div_lt_one (add_pos one_pos F.cp)).mpr (lt_one_add _))

theorem small : F.T < 1 := by
  have h : 2*F.T/(1+F.T) < 1 := by
    linarith only [F.strict,div_pos F.bp (add_pos one_pos F.bp),
      div_pos F.up (sub_pos.mpr F.uw)]
  rw [div_lt_one (add_pos one_pos F.tp)] at h
  linarith only [h]

theorem sum : F.S + F.U < 1 := by
  have hu := sub_pos.mpr F.uw
  have h₁ : F.B/(1+F.T) ≤ F.B/(1+F.B) := by have := F.bp; gcongr; exact F.bt.le
  have h₂ : F.U/(1+F.T) ≤ F.U/(1-F.U) := by
    have := F.up
    gcongr
    linarith only [F.up,F.tp]
  have he : 2*F.T/(1+F.T)+F.B/(1+F.T)+F.U/(1+F.T) < 1 := by
    linarith only [F.strict,h₁,h₂]
  rw [← add_div,← add_div,div_lt_one (add_pos one_pos F.tp)] at he
  unfold S
  linarith only [he]

theorem exact_charge :
    F.T + 2*F.U + F.U*F.B + (2-F.U)*(F.T*F.B) < 1 := by
  have h := F.strict
  have := F.tp
  have := F.bp
  have := sub_pos.mpr F.uw
  field_simp at h
  linarith only [h]

theorem scaled : 2*F.T/F.C < 1-F.T*F.L := by
  have ht := F.tp
  have hb := F.bp
  have hc := F.cp
  have hu := sub_pos.mpr F.uw
  have h₁ : 2*F.T + (1+F.T)*(F.B/(1+F.B)+F.U/(1-F.U))*(1+F.C) <
      F.C*(1-F.T) := by
    have h := mul_lt_mul_of_pos_left F.charge (mul_pos (add_pos one_pos ht)
      (add_pos one_pos hc))
    field_simp at h ⊢
    linarith only [h]
  have h₂ : F.T*F.L-F.T ≤ (1+F.T)*(F.B/(1+F.B)+F.U/(1-F.U)) := by
    have hh : F.T*F.B < 1 := (mul_lt_of_lt_one_right ht (F.bt.trans F.small)).trans F.small
    unfold L
    field_simp
    linarith only [mul_pos (add_pos F.bp F.up) (sub_pos.mpr hh)]
  have h₃ := mul_le_mul_of_nonneg_left h₂ hc.le
  rw [div_lt_iff₀ hc]
  linarith only [h₁,h₃,mul_pos (add_pos one_pos ht)
    (add_pos (div_pos hb (add_pos one_pos hb)) (div_pos F.up hu))]

theorem strong : 2*F.T/F.C < 1-F.T := by
  have h : 1 < F.L := (one_lt_div (sub_pos.mpr F.uw)).mpr
    (by linarith only [F.bp,F.up])
  exact F.scaled.trans (sub_lt_sub_left (lt_mul_of_one_lt_right F.tp h) _)

theorem sum_low : 2*(1+F.s)*F.U < F.S := by
  have h := (mul_lt_mul_of_pos_right F.kp (mul_pos F.up F.vp)).trans_eq F.prod.symm
  have h₁ := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left F.uv F.up)
    (pow_pos (add_pos one_pos F.sp) 2)
  apply lt_of_pow_lt_pow_left₀ (n := 2) F.sn.le
  unfold S
  linarith only [h₁,h,sq_nonneg (F.T-F.B)]

theorem third : 3*F.U < 1 := by
  linarith only [F.sum_low,F.sum,mul_pos F.sp F.up]

end Window

end
end SPR.N9.DoubleFour

