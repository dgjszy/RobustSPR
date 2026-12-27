import SPR.N9.FreeMass.Gain

/-!
# The last root spacing exceeds one third of the third gap on either axis
-/

noncomputable section
namespace SPR.N9.Width115.Axis
open Polynomial
variable (D : Axis)

private theorem pure_third {a b u x : ℝ} (hu : 0 < u) (hx : 0 < x)
    (ha : u < a) (hb : u < b) :
    (u - 3 * x) * (a * b + (u + x) * (a + b + x)) < 3 * (u * (a * b)) := by
  have hap := hu.trans ha
  have hbp := hu.trans hb
  have h₁ := mul_lt_mul_of_pos_right hb (mul_pos hu hap)
  have h₂ := mul_lt_mul_of_pos_right ha (mul_pos hu hbp)
  have h₃ := mul_lt_mul_of_pos_right (mul_lt_mul ha hb.le hu hap.le) hx
  have h₄ := mul_pos (mul_pos hx (add_pos hu hx)) (add_pos (add_pos hap hbp) hx)
  have h₅ := mul_pos hx (mul_pos hap hbp)
  linarith only [h₁,h₂,h₃,h₄,h₅,mul_pos (sq_pos_of_pos hx) (add_pos (add_pos hap hbp) hx)]

theorem third_tail : D.γ - D.k < 3 * (D.n - D.γ) := by
  have h := pure_third (sub_pos.mpr D.kg) (sub_pos.mpr D.gd)
    (sub_lt_sub_left (D.ai.trans D.ik) D.γ) (sub_lt_sub_left D.ik D.γ)
  have he : (D.γ - D.k - 3 * (D.δ - D.γ)) * D.divisor < 3 * ((D.γ - D.k) * D.before) := by
    unfold divisor before sumGap
    convert h using 1
    ring
  have hs := (div_le_iff₀ D.divisor_pos).mp D.space
  have hu : D.γ - D.k - 3 * (D.δ - D.γ) < 3 * D.opening := by
    apply lt_of_mul_lt_mul_right _ D.divisor_pos.le
    linarith only [he,hs]
  linarith only [hu,D.excess_nonneg]


end SPR.N9.Width115.Axis
end
