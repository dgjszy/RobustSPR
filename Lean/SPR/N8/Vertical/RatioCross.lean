import Mathlib.Tactic

/-!
# Clearing the two early denominators in the chord measurement
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

theorem cross {a b u d A B U O L M T x y : ℝ}
    (hd : 0 < d) (hu : u < d) (ht : 0 < T) (ha : A < 1) (hb : B < 1)
    (h₁ : (1 - A) ^ 2 * L = T * x) (h₂ : (1 - A) * a = d * (O - A))
    (h₃ : (1 - A) * (u - a) = (d - u) * (U + A))
    (h₄ : (1 - B) ^ 2 * M = T * y) (h₅ : (1 - B) * b = d * (O - B))
    (h₆ : (1 - B) * (u - b) = (d - u) * (U + B))
    (hh : b ^ 2 * L * (u - a) < M * a ^ 2 * (u - b)) :
    x * (O - B) ^ 2 * (U + A) * (1 - B) < y * (O - A) ^ 2 * (U + B) * (1 - A) := by
  have hp := sub_pos.mpr hu
  have hx := sub_pos.mpr ha
  have hy := sub_pos.mpr hb
  have h : ((1-A)^2*L)*((1-B)*b)^2*((1-A)*(u-a))*(1-B) <
      ((1-B)^2*M)*((1-A)*a)^2*((1-B)*(u-b))*(1-A) := by
    convert mul_lt_mul_of_pos_left hh
      (show 0 < (1-A)^3*(1-B)^3 by positivity) using 1 <;>
      simp only [pow_succ,pow_zero,one_mul,mul_assoc,mul_comm,mul_left_comm]
  rw [h₁,h₂,h₃,h₄,h₅,h₆] at h
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ T*d^2*(d-u) by positivity)
  convert h using 1 <;> simp only [mul_pow,mul_assoc,mul_comm,mul_left_comm]

end
end SPR.N8.Vertical
