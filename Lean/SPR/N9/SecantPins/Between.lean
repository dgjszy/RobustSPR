import SPR.N9.SecantPins.Revised

/-!
# Interpolate the two original derivative identities anywhere between their pins
-/
namespace SPR.N9.SecantPins
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SPR.N8 Filter Set
open Fourth (Rate)
open Terminal.Frame
variable (C : Layout)

variable {u t v s : ℝ}

theorem scale_left {a : ℝ} (ha : a ≤ s) (hs : s < u) (ht : u < t) (hv : t < v) :
    left a u * left a v * left s t ≤ left a t * left a v * left s u := by
  have hu := sub_pos.mpr hs
  have h₁ := sub_pos.mpr (hs.trans ht)
  have h₂ := sub_pos.mpr (ha.trans_lt hs)
  have h₃ := sub_pos.mpr (ha.trans_lt (hs.trans ht))
  have h : left a u * left s t ≤ left a t * left s u := by
    unfold left
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_pos.mpr ht).le]
  linarith only [mul_le_mul_of_nonneg_right h
    (left_pos (ha.trans_lt (hs.trans (ht.trans hv)))).le]

theorem scale_right {a : ℝ} (hs : s < u) (ht : u < t) (hv : t < v) (ha : v < a) :
    right a u * right a v * left s t ≤ right a t * right a v * left s u := by
  have h := one_div_le_one_div_of_le (sub_pos.mpr (hv.trans ha)) (sub_le_sub_left ht.le a)
  have h' := one_div_le_one_div_of_le (sub_pos.mpr hs) (sub_le_sub_right ht.le s)
  exact mul_le_mul (mul_le_mul_of_nonneg_right h (right_pos ha).le) h'
    (left_pos (hs.trans ht)).le (mul_pos (right_pos (hv.trans ha)) (right_pos ha)).le

theorem between {t : ℝ} (ht : t ∈ Ioo C.u C.v) :
    left C.s t * left C.s C.v ≤ 2*left C.a t*left C.a C.v +
      2*left C.b t*left C.b C.v + right C.p t*right C.p C.v +
      2*right C.q t*right C.q C.v + 3*(1/t)*(1/C.v) := by
  have h := product_cap (source C).good (first C) (last C)
  change left C.s C.u * left C.s C.v ≤ 2*left C.a C.u*left C.a C.v +
    2*left C.b C.u*left C.b C.v + right C.p C.u*right C.p C.v +
    2*right C.q C.u*right C.q C.v + 3*(1/C.u)*(1/C.v) at h
  have h₀ := scale_left ((πpos C).trans (C.πb.trans C.bs)).le C.su ht.1 ht.2
  simp only [left,sub_zero] at h₀
  apply le_of_mul_le_mul_left _ (left_pos C.su)
  change (1/C.u)*(1/C.v)*left C.s t ≤ (1/t)*(1/C.v)*left C.s C.u at h₀
  linarith only [h₀,scale_left ((ab C).trans C.bs).le C.su ht.1 ht.2,
    scale_left C.bs.le C.su ht.1 ht.2,scale_right C.su ht.1 ht.2 (vp C),
    scale_right C.su ht.1 ht.2 (vq C),
    mul_le_mul_of_nonneg_right h (left_pos (C.su.trans ht.1)).le]

end
end SPR.N9.SecantPins
