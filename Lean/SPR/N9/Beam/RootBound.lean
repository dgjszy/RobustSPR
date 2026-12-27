import Mathlib.Tactic

/-!
# The geometric mean leaves a strict gap at the first pair
-/

namespace SPR.N9.Beam

noncomputable section


variable {m x y Z Δ c t : ℝ}

theorem joint_square (hm : 0 < m) (hx : 0 < 1 - x * m) (hy : 0 < 1 - y * m)
    (hs : 1 - Δ < x + y) :
    4 * ((1 - x * m) * (1 - y * m)) < (2 - (1 - Δ) * m) ^ 2 := by
  have hu : (1 - x * m) + (1 - y * m) < 2 - (1 - Δ) * m := by
    linarith only [mul_lt_mul_of_pos_right hs hm]
  have hh := mul_self_lt_mul_self (add_pos hx hy).le hu
  linarith only [hh,sq_nonneg ((1 - x * m) - (1 - y * m))]

theorem early_root_cost (hm : 0 < m) (hm' : m < 1)
    (hz : 0 < Z) (hz' : Z < 1) (ht : 0 < t) (ht' : t ^ 2 = 1 - Z)
    (hd : 0 < Δ) (he : c * Z = Z - m) (hu : (1 - m) * (c + Δ * m) < c)
    (hb : 4 * ((1 - m) * (c + Δ * m)) < c * (2 - (1 - Δ) * m) ^ 2) :
    (1 + t) * Δ < 1 - t := by
  have hc' : c < 1 - m := by
    apply lt_of_mul_lt_mul_right _ hz.le
    linarith only [he,mul_lt_mul_of_pos_left hz' hm]
  have ht₀ : Δ < 1 := by
    apply lt_of_mul_lt_mul_right _ (mul_pos hm (sub_pos.mpr hm')).le
    linarith only [hu,mul_lt_mul_of_pos_left hc' hm]
  have h₁ : 4 * Δ * (1 - Z) < (1 - Δ) ^ 2 * Z := by
    apply lt_of_mul_lt_mul_right _ (pow_pos hm 2).le
    have he' : c * Z = Z - m := he
    have h₂ := mul_lt_mul_of_pos_right hb hz
    have h₃ := mul_pos (pow_pos (sub_pos.mpr ht₀) 2) (pow_pos hm 3)
    linear_combination h₂ + h₃ + (4 * Δ * m + (1 - Δ) ^ 2 * m ^ 2) * he'
  apply lt_of_mul_lt_mul_right _ (add_pos (mul_pos ht (add_pos one_pos hd))
    (sub_pos.mpr ht₀)).le
  linear_combination h₁ + 4 * Δ * ht' + (1 - Δ) ^ 2 * ht'

end
end SPR.N9.Beam

