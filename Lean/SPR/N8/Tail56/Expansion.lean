import SPR.N8.Five.Strict

/-!
# A lower bound on the product of the three short ratios
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

open Five Five.Coordinates

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

def rate (a z v : ℝ) := (v-a)/(v-z)

theorem step {a z u v : ℝ} (ht : 0 ≤ a) (ha : a < z) (hz : z < u) (hu : u < v) :
    1 ≤ rate a z v ∧
    1 + (v - u) / u * (rate a z v - 1) ≤ (u - a) * (v - z) / ((v - a) * (u - z)) := by
  have hv := ha.trans (hz.trans hu)
  have h₁ := sub_pos.mpr hv
  have h₂ := sub_pos.mpr (hz.trans hu)
  have h₃ := sub_pos.mpr hz
  have h₄ := ht.trans_lt (ha.trans hz)
  unfold rate
  refine ⟨(one_le_div h₂).mpr (by linarith),?_⟩
  have hd : 0 ≤ u*(v-z)-(v-a)*(u-z) := by
    linarith only [mul_nonneg (ht.trans ha.le) (sub_pos.mpr hu).le,mul_nonneg ht h₃.le]
  field_simp
  linarith only [mul_nonneg (mul_pos (sub_pos.mpr hu) (sub_pos.mpr ha)).le hd]

theorem expand {a b c t x y z : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (ht : 0 < t)
    (hx : 1 + t * (a - 1) ≤ x) (hy : 1 + t * (b - 1) ≤ y) (hz : 1 + t * (c - 1) ≤ z) :
    1 + t * (a + b + c - 3) ≤ x * y * z := by
  have h₁ : 1 ≤ x := (le_add_of_nonneg_right (mul_nonneg ht.le (sub_nonneg.mpr ha))).trans hx
  have h₂ : 1 ≤ y := (le_add_of_nonneg_right (mul_nonneg ht.le (sub_nonneg.mpr hb))).trans hy
  have h₃ : 1 ≤ z := (le_add_of_nonneg_right (mul_nonneg ht.le (sub_nonneg.mpr hc))).trans hz
  linarith only [hx,hy,hz,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂),
    mul_nonneg (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le h₁ h₂)) (sub_nonneg.mpr h₃)]

end
end SPR.N8.Tail56
