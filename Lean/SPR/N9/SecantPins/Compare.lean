import SPR.N9.SecantPins.Charge

/-!
# Monotone scaled differences on both sides of the middle interval
-/
namespace SPR.N9.SecantPins
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SPR.N8 Filter Set
open Fourth (Rate)
open Terminal.Frame
variable (C : Layout)

variable {a b t v : ℝ}

theorem left_down (ha : 0 < a) (hat : a < t) (htv : t < v) :
    v*left a v ≤ t*left a t := by
  have h := sub_pos.mpr hat
  have k := sub_pos.mpr (hat.trans htv)
  unfold left
  field_simp
  linarith only [mul_pos ha (sub_pos.mpr htv)]

theorem left_gap (hb : 0 < b) (hba : b < a) (hat : a < t) (htv : t < v) :
    v*(left a v-left b v) ≤ t*(left a t-left b t) := by
  have eq (x : ℝ) (h : a < x) :
      x*(left a x-left b x) = x*left a x*left b x*(a-b) := by
    have h₁ := sub_pos.mpr h
    have h₂ := sub_pos.mpr (hba.trans h)
    unfold left
    field_simp
    ring
  have h := hba.trans hat
  rw [eq v (hat.trans htv),eq t hat]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (left_down (hb.trans hba) hat htv)
    (one_div_le_one_div_of_le (sub_pos.mpr h) (sub_le_sub_right htv.le _))
    (left_pos (h.trans htv)).le (mul_pos (hb.trans h) (left_pos hat)).le)
    (sub_pos.mpr hba).le

theorem right_up (ht : 0 < t) (htv : t < v) (hv : v < a) :
    t*right a t ≤ v*right a v := by
  exact mul_le_mul htv.le (one_div_le_one_div_of_le (sub_pos.mpr hv)
    (sub_le_sub_left htv.le _)) (right_pos (htv.trans hv)).le (ht.trans htv).le

theorem right_gap (ht : 0 < t) (htv : t < v) (hv : v < a) (hab : a < b) :
    t*(right a t-right b t) ≤ v*(right a v-right b v) := by
  have eq (x : ℝ) (h : x < a) :
      x*(right a x-right b x) = x*right a x*right b x*(b-a) := by
    have h₁ := sub_pos.mpr h
    have h₂ := sub_pos.mpr (h.trans hab)
    unfold right
    field_simp
    ring
  have h := hv.trans hab
  rw [eq t (htv.trans hv),eq v hv]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (right_up ht htv hv)
    (one_div_le_one_div_of_le (sub_pos.mpr h) (sub_le_sub_left htv.le _))
    (right_pos (htv.trans h)).le (mul_pos (ht.trans htv) (right_pos hv)).le)
    (sub_pos.mpr hab).le

theorem slope_up (ht : 0 < t) (htv : t < v) :
    t*Middle.slope (E C) t ≤ v*Middle.slope (E C) v := by
  simp only [Middle.slope,← mul_div_assoc]
  exact Laurent.monotone (source C).good ht htv

end
end SPR.N9.SecantPins
