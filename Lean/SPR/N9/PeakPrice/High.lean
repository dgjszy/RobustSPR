import SPR.N9.Chord9.Physical

/-!
# Recenter a strict high-pair descent at the maximizing row

The high product is divided by the extra factor 1 − bt. Evaluating the
quotient at x and y bounds the very price factor needed at b. The positive
product of the two shifted distances gives a strict remainder.
-/

noncomputable section
namespace SPR.N9.PeakPrice
open Secant

variable {x y b L I h : ℝ}

/-- Before discarding the remainder the slope inequality is exact. -/
theorem remainder (hxy : x < y) (hb : b*x < 1) (hh : h*x < 1) (hy : h*y < 1)
    (hd : pair L I h y * (1-b*x) < pair L I h x * (1-b*y)) :
    (h-b) * pair L I h x * (1-b*y) + (y-x)*(L-b)*(I-b) <
      ((L-b)*(1-I*x) + (I-b)*(1-L*x)) * (1-b*y) := by
  have hp := sub_pos.mpr hxy
  have he : pair L I h x * (1-h*x) = (1-L*x)*(1-I*x) :=
    div_mul_cancel₀ _ (sub_pos.mpr hh).ne'
  have hf : pair L I h y * (1-h*y) = (1-L*y)*(1-I*y) :=
    div_mul_cancel₀ _ (sub_pos.mpr hy).ne'
  have ha := mul_lt_mul_of_pos_right hd (mul_pos (sub_pos.mpr hb) (sub_pos.mpr hy))
  apply lt_of_mul_lt_mul_left _ hp.le
  have h₁ := congrArg (fun z : ℝ => z * ((1-b*x)*(1-b*x))) hf
  have h₂ := congrArg (fun z : ℝ => z * ((1-b*y)*(1-b*y))) he
  dsimp only at h₁ h₂
  linarith only [ha,h₁,h₂]

theorem high (hxy : x < y) (hb : b*x < 1) (hb' : b*y < 1)
    (hh : h*x < 1) (hy : h*y < 1) (hl : b < L) (hi : b < I)
    (hd : pair L I h y * (1-b*x) < pair L I h x * (1-b*y)) :
    (h-b) * pair L I h x < (L-b)*(1-I*x) + (I-b)*(1-L*x) := by
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hb').le
  exact (lt_add_of_pos_right _ (mul_pos (mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hl))
    (sub_pos.mpr hi))).trans (remainder hxy hb hh hy hd)

end SPR.N9.PeakPrice
end
