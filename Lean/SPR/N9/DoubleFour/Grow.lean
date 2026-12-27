import SPR.N9.DoubleFour.Charge

/-!
# Cancellation in the growth comparison at c and d
-/

namespace SPR.N9.DoubleFour

noncomputable section


namespace Window
variable (F : Window)

theorem reduced :
    F.κ * ((1 - F.U) * (1 - F.V)) < F.s^2 * (F.κ + F.D + F.S) := by
  have h := F.grow
  apply (mul_lt_mul_iff_right₀ F.dp).mp
  rw [F.ss,S] at *
  linarith only [h,F.prod,congrArg (fun t ↦ F.D * t) F.prod]

def limit := (1 + 2*F.s)*(1-F.U) - 2*F.s^2*(1+F.s)

theorem limit_lt : F.limit < F.M*(1-F.U) := by
  have h₁ : F.k * ((1-F.U)*(1-F.V)) < F.s^2 * (F.k + F.D + F.S) := by
    have hh := F.reduced
    have h₂ := mul_lt_mul_of_pos_left (sub_pos.mpr (show F.k < F.κ from F.kp))
      (mul_pos (pow_pos F.sp 2) (add_pos F.dp F.sn))
    apply (mul_lt_mul_iff_right₀ F.κp).mp
    linarith only [h₂,mul_lt_mul_of_pos_left hh (one_pos.trans F.ko)]
  have h₂ := mul_lt_mul_of_pos_left F.sum (pow_pos F.sp 2)
  have h₃ := mul_lt_mul_of_pos_right F.lower (sub_pos.mpr F.uw)
  unfold k at h₁ h₃
  unfold limit
  linarith only [h₁,h₂,h₃,congrArg (fun t ↦ F.s^2 * t) F.ss]

theorem ratio_lt (hs : F.s * (1 + F.s) < 1) : F.T < F.M := by
  have hs' : F.s < 2/3 := by nlinarith only [hs,sq_nonneg (F.s-2/3)]
  have ht : F.s < 1 - F.U := by linarith only [hs',F.third]
  have hm : 1-2*F.U < F.M := by
    apply (mul_lt_mul_iff_left₀ (sub_pos.mpr F.uw)).mp
    have h := F.limit_lt
    unfold limit at h
    linarith only [h,mul_lt_mul_of_pos_left hs F.sp,
      mul_lt_mul_of_pos_right ht F.up]
  by_contra! he
  have h₁ := mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr (F.um.le.trans he))
  have h₂ := mul_lt_mul_of_pos_left F.sum F.tp
  have h₃ := mul_lt_mul_of_pos_left hm F.tp
  unfold S at h₂
  linarith only [h₁,h₂,h₃,F.product]

end Window

end
end SPR.N9.DoubleFour

