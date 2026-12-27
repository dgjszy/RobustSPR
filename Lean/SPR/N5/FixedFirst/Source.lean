import SPR.N5.FixedFirst.Shear

/-!
# Physical parameters for the two quintic constructions

Each normalized pair of exterior edges is obtained by changing only the
slope. Strict inequalities on the two sides give a strictly positive
linear - coefficient gap on the even axis even when its slope is fixed.
-/

namespace SPR.N5.FixedFirst

open Polynomial General General.WideBoxes General.RadiusBound Proper

noncomputable section

variable {K : RawBox 5} (S : Cuts K) (fixed : K.lower 1 = K.upper 1)

private theorem strict_gap :
    K.upper 4 / K.lower 4 * (1 + K.upper 0 / (K.upper 4 * S.l^2)) <
      K.lower 0 / (K.lower 4 * S.l * S.r) + S.r / S.l := by
  have hl := S.hl
  have hr := S.hr
  have h₁ := S.eu_neg
  have h₂ := S.el_pos
  have h₃ := K.positive 4
  have h₄ := upper_pos K 4
  simp only [eu, el, edge] at h₁ h₂
  field_simp
  linarith only [mul_neg_of_neg_of_pos h₁ hr, mul_pos h₂ hl,
    mul_le_mul_of_nonneg_right (K.ordered 2) (mul_pos hl hr).le]

/-- All the shape parameters are obtained before choosing a denominator. -/
def rawSource : Frame where
  p := K.lower 0 / (K.lower 4 * S.l * S.r)
  c := K.upper 1 / (K.upper 5 * S.l * S.r)
  x := K.upper 0 / (K.upper 4 * S.l^2)
  z := S.r / S.l
  A := K.upper 4 / K.lower 4
  B := K.upper 5 / K.lower 5
  q := K.lower 1 / (K.lower 5 * S.l^2)
  hp := div_pos (K.positive 0) (mul_pos (mul_pos (K.positive 4) S.hl) S.hr)
  pl := (div_lt_one (mul_pos (mul_pos (K.positive 4) S.hl) S.hr)).mpr S.small
  hc := (one_lt_div (mul_pos (mul_pos (upper_pos K 5) S.hl) S.hr)).mpr S.large
  cx := by
    have hl := S.hl
    have hr := S.hr
    have h₄ := upper_pos K 4
    have h₅ := upper_pos K 5
    apply le_trans (b := S.m / S.l)
    · field_simp
      linarith only [S.odd]
    · field_simp
      linarith only [S.even]
  ha := (one_le_div (K.positive 4)).mpr (K.ordered 4)
  hb := (one_le_div (K.positive 5)).mpr (K.ordered 5)
  prod := by
    have hl := S.hl
    have hr := S.hr
    have h₄ := K.positive 4
    have h₅ := upper_pos K 4
    field_simp
    exact K.ordered 0
  room := strict_gap S
  odd := S.odd_gap
  upper := by
    have hl := S.hl
    have hr := S.hr
    have h₅ := upper_pos K 5
    have h₅' := K.positive 5
    field_simp
    exact K.ordered 1

abbrev source (_fixed : K.lower 1 = K.upper 1) := rawSource S

theorem q_fixed (hf : K.lower 1 = K.upper 1) :
    (rawSource S).q = (rawSource S).B * (rawSource S).c * (rawSource S).z := by
  have hl := S.hl
  have hr := S.hr
  have h₅ := upper_pos K 5
  have h₅' := K.positive 5
  simp only [rawSource, hf]
  field_simp

end
end SPR.N5.FixedFirst
