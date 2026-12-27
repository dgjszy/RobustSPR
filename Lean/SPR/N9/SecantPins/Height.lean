import SPR.N9.SecantPins.Inner

/-!
# Eliminate the weak poles in the curvature estimate
-/
namespace SPR.N9.SecantPins
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SPR.N8 Filter Set
open Fourth (Rate)
open Terminal.Frame
variable (C : Layout)

def height := left C.η C.K * left C.η C.v + (H C + budget C)^2 + 7*(1/C.K)*(1/C.v)

theorem ηK : C.η < C.K := C.ηu.trans (uK C)
theorem Kpos : 0 < C.K := C.zero_u.trans (uK C)
theorem height_pos : 0 < height C :=
  add_pos (add_pos_of_pos_of_nonneg (mul_pos (left_pos (ηK C)) (left_pos C.ηv)) (sq_nonneg _))
    (mul_pos (mul_pos (by norm_num) (one_div_pos.mpr (Kpos C))) (one_div_pos.mpr C.zero_v))

theorem height_bound {t : ℝ} (ht : t ∈ Ioo C.K C.v) :
    speed C t < (C.v-t) * height C := by
  have hr : left C.r t < left C.η C.K := one_div_lt_one_div_of_lt
    (sub_pos.mpr (ηK C)) (sub_lt_sub ht.1 C.rη)
  have hr' := lt_left C.rη C.ηv
  have h₁ := mul_lt_mul_of_pos_right hr (left_pos (rv C))
  have h₂ := mul_lt_mul_of_pos_left hr' (left_pos (ηK C))
  have hh : right C.h t ≤ H₀ C := one_div_le_one_div_of_le
    (sub_pos.mpr (vh C)) (sub_le_sub_left ht.2.le _)
  have hl : right C.l t ≤ eL C := one_div_le_one_div_of_le
    (sub_pos.mpr ((vq C).trans C.ql)) (sub_le_sub_left ht.2.le _)
  have he : H₀ C + eL C ≤ H C + budget C := by
    have h := paid C
    unfold debit eH at h
    linarith only [h,pos_a C,pos_r C,pos_b C,pos_p C,pos_q C]
  have h₃ := right_pos (vh C)
  have h₄ := pos_l C
  have h₅ := pow_le_pow_left₀ (add_pos h₃ h₄).le he 2
  have hz := mul_le_mul_of_nonneg_right
    (one_div_le_one_div_of_le (Kpos C) ht.1.le) (one_div_pos.mpr C.zero_v).le
  apply (speed_bound C ⟨(uK C).trans ht.1,ht.2⟩).trans_lt
  apply mul_lt_mul_of_pos_left _ (sub_pos.mpr ht.2)
  simp only [H₀,eL] at hh hl h₄ h₅
  unfold height
  linarith only [h₁,h₂,h₅,hz,mul_le_mul_of_nonneg_right hh h₃.le,
    mul_le_mul_of_nonneg_right hl h₄.le,mul_pos h₃ h₄]

end
end SPR.N9.SecantPins
