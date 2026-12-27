import SPR.N9.DoubleFour.Charge

/-!
# Cancellation after multiplying both slopes by the distance from b
-/

namespace SPR.N9.DoubleFour

noncomputable section


namespace Window
variable (F : Window)

theorem peak :
    4 / (1 - F.V) - 1 / (F.D - F.V) ≤ 1 / F.s ^ 2 := by
  have h₁ := sub_pos.mpr F.vw
  have h₂ := sub_pos.mpr F.vd
  rw [F.ss]
  have h₃ := sub_pos.mpr F.dw
  field_simp
  linarith only [sq_nonneg (F.D-F.V-(1-F.D))]

theorem combined :
    F.κ < 5/2*(1-F.T*F.L) + F.T*F.L/F.s^2 := by
  have h₁ : F.L < (F.D+F.B)/(F.D-F.U) := by
    rw [L,div_lt_div_iff₀ (sub_pos.mpr F.uw) (sub_pos.mpr F.ud)]
    linarith only [mul_pos (add_pos F.bp F.up) (sub_pos.mpr F.dw)]
  have h₂ := div_lt_div_of_pos_right h₁ (sub_pos.mpr F.vd)
  have h₃ := mul_le_mul_of_nonneg_left F.peak F.lp.le
  have h₄ : F.κ/F.T < 5/F.C+F.L/F.s^2 := by
    unfold L at h₂ h₃ ⊢
    have hw := F.weighted
    simp only [div_eq_mul_inv,mul_inv_rev] at h₂ h₃ hw ⊢
    linarith only [hw,h₂,h₃]
  rw [div_lt_iff₀ F.tp] at h₄
  have ha := F.scaled
  simp only [div_eq_mul_inv] at h₄ ha ⊢
  linarith only [h₄,ha]

theorem not_large : F.s * (1 + F.s) < 1 := by
  by_contra! hs
  have hs' : 3/5 < F.s := by
    by_contra! h
    linarith only [hs,mul_le_mul_of_nonneg_left h F.sp.le,h]
  have hc : 5/2 < F.k := by unfold k; nlinarith only [hs',sq_nonneg (F.s-3/5)]
  have hh : 1/F.s^2 ≤ F.k := by
    rw [div_le_iff₀ (pow_pos F.sp 2),k,mul_comm,← mul_pow]
    simpa using pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num) hs 2
  have hn := (div_pos (mul_pos (by norm_num : (0:ℝ) < 2) F.tp) F.cp).trans F.scaled
  have he := mul_le_mul_of_nonneg_left hh (mul_pos F.tp F.lp).le
  rw [← mul_div_assoc, mul_one] at he
  linarith only [F.combined,he,mul_lt_mul_of_pos_right hc hn,
    show F.k < F.κ from F.kp]

end Window

end
end SPR.N9.DoubleFour

