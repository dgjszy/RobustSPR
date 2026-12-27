import SPR.N9.Short66.Quadratic

/-!
# Monotonicity up to the full root-price cap
-/
namespace SPR.N9.Short66
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone Cross.Split

theorem root_one {z : ℝ} (hz : 0 < z) : 1 ≤ root z := by
  rw [root,le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg z]

theorem root_sq {z : ℝ} (hz : 0 < z) (hu : z ≤ 1) : 2*z ≤ (root z)^2 := by
  have hd : 0 < 1+z := by positivity
  unfold root
  field_simp
  linarith only [pow_le_one₀ hz.le hu (n := 2),pow_nonneg hz.le 4]

private theorem slope {z Y l : ℝ} (hz : 0 < z) (hu : z ≤ 1)
    (hy : 0 < Y) (hl : 0 < l) (hr : l*Y*root z ≤ 1) :
    3*z*l*Y + 2*z^2*l^2*Y^2/(1+z) ≤ 2*root z := by
  have ht := root_pos hz
  have hp : l*Y ≤ 1 := (le_mul_of_one_le_right (mul_pos hl hy).le (root_one hz)).trans hr
  have h₀ : 2*z^2*l^2*Y^2/(1+z) ≤ z*l*Y := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2*z^2*l*Y),
      mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ z*l*Y)]
  have h₁ : 2*z*l*Y ≤ root z := by
    apply le_of_mul_le_mul_right _ ht
    linarith only [mul_le_mul_of_nonneg_left hr hz.le,root_sq hz hu]
  linarith only [h₀,h₁]

theorem price_le {z y Y l : ℝ} (hz : 0 < z) (hu : z ≤ 1)
    (hy : 0 < y) (hh : y ≤ Y) (hl : 0 < l) (hr : l*Y*root z ≤ 1) :
    price z l y ≤ price z l Y := by
  have hY := hy.trans_le hh
  have hd : 0 < 1+z := by positivity
  have ht := root_pos hz
  have he := slope hz hu hY hl hr
  field_simp at he
  have hk := mul_le_mul_of_nonneg_right he
    (show 0 ≤ (Y-y)*(Y+y) by have := sub_nonneg.mpr hh; positivity)
  have p₁ := mul_nonneg (by positivity : 0 ≤ z*l*(1+z)*(Y+2*y)) (sq_nonneg (Y-y))
  have p₂ := mul_nonneg (by positivity : 0 ≤ z^2*l^2*(Y+y)^2) (sq_nonneg (Y-y))
  unfold price
  field_simp
  linarith only [hk,p₁,p₂]

end
end SPR.N9.Short66
