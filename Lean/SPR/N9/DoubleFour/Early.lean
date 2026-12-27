import SPR.N9.DoubleFour.Grow

/-!
# The first logarithmic derivative excludes small s
-/

namespace SPR.N9.DoubleFour

noncomputable section


namespace Window
variable (F : Window)

theorem read_early :
    0 < (1 + 2*F.U-F.M)/(1+F.M) + F.U/(F.D-F.U) - 2*F.U/(1-F.U) := by
  have hm := F.mp
  have hu := F.up
  have ht := F.tp
  have hb := F.bp
  have he : 2*F.U/(F.U+F.T)+2*F.U/(F.U+F.B)-1 =
      (F.S+3*F.U-F.M)/(F.S+F.U+F.M) := by
    unfold S
    field_simp
    linear_combination -2 * (F.T + F.B + 2*F.U) * F.product
  have hh : (F.S+3*F.U-F.M)/(F.S+F.U+F.M) < (1+2*F.U-F.M)/(1+F.M) := by
    rw [div_lt_div_iff₀ (add_pos (add_pos F.sn hu) hm) (add_pos one_pos hm)]
    linarith only [mul_pos (sub_pos.mpr F.sum) (sub_pos.mpr F.um)]
  linarith only [F.early,he,hh]

variable (hs : F.s ≤ 1 / 2)
include hs

theorem m_large : 1 < F.M := by
  have h₀ : F.s*(1+F.s) < 1-F.U := by
    have h : (3+2*F.s)*F.U < 1 := by linarith only [F.sum_low,F.sum]
    have ha : F.s*(3+2*F.s) ≤ 2 := by
      linarith only [hs,mul_le_mul_of_nonneg_left hs F.sp.le]
    apply (mul_lt_mul_iff_right₀ (show 0 < 3+2*F.s by linarith only [F.sp])).mp
    linarith only [h,mul_le_mul_of_nonneg_right ha (add_pos one_pos F.sp).le]
  apply (mul_lt_mul_iff_left₀ (sub_pos.mpr F.uw)).mp
  have h := F.limit_lt
  unfold limit at h
  linarith only [h,mul_lt_mul_of_pos_left h₀ F.sp]

theorem small_first : F.U < 1/6 := by
  by_contra! h
  have hu := (lt_mul_of_one_lt_left F.up (F.m_large hs)).trans_eq F.product.symm
  have ht : (2:ℝ)/5 < F.T := by
    have hh := hu.trans (mul_lt_mul_of_pos_left F.bt F.tp)
    by_contra! hn
    linarith only [hh,h,mul_le_mul_of_nonneg_left hn F.tp.le,hn]
  have hv : 5/3 < 2-F.U := by linarith only [F.third]
  have h₀ := mul_lt_mul_of_pos_right hv (mul_pos F.tp F.bp)
  linarith only [F.exact_charge,h,hu,h₀,ht,mul_pos F.up F.bp]

theorem barrier : (1+F.U)*(F.s^2+F.s)-(1-F.U)-2*F.U^2*(1-F.U) < 0 := by
  have h : F.s^2+F.s ≤ 3/4 := by
    linarith only [hs,mul_le_mul_of_nonneg_left hs F.sp.le]
  have hp : 0 < 72*F.U^2 - 60*F.U + 53 := by
    linarith only [sq_nonneg (12*F.U-5)]
  linarith only [mul_le_mul_of_nonneg_left h (add_pos one_pos F.up).le,
    mul_pos (sub_pos.mpr (F.small_first hs)) hp]

end Window

end
end SPR.N9.DoubleFour

