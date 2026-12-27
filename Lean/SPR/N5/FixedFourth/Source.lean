import SPR.N5.FixedFourth.Shear
import SPR.N5.Proper.Normalize

/-!
# Normalizing a quintic with a fixed fourth coefficient

Both even edges have the same top coefficient. Their strict separation
after the two cut adjustments is what makes p + z > 1 + x strict.
-/

namespace SPR.N5.FixedFourth

open General General.WideBoxes Proper

noncomputable section

variable {K : RawBox 5} (S : Cuts K) (fixed : K.lower 4 = K.upper 4)

include fixed in
private theorem strict_gap :
    1 + K.upper 0 / (K.lower 4 * S.l^2) < K.lower 0 / (K.lower 4 * S.l * S.r) + S.r / S.l := by
  have hl := S.hl
  have hr := S.hr
  have h₁ := S.eu_neg
  have h₂ := S.el_pos
  have h₃ := K.positive 4
  simp only [eu, el, edge, ← fixed] at h₁ h₂
  field_simp
  linarith only [mul_neg_of_neg_of_pos h₁ hr, mul_pos h₂ hl,
    mul_le_mul_of_nonneg_right (K.ordered 2) (mul_pos hl hr).le]

/-- The normalized rectangle of actual upper and lower edges. -/
def source (fixed : K.lower 4 = K.upper 4) : Ends where
  p := K.lower 0 / (K.lower 4 * S.l * S.r)
  c := K.upper 1 / (K.upper 5 * S.l * S.r)
  x := K.upper 0 / (K.lower 4 * S.l^2)
  z := S.r / S.l
  q := K.lower 1 / (K.lower 5 * S.l^2)
  B := K.upper 5 / K.lower 5
  hp := div_pos (K.positive 0) (mul_pos (mul_pos (K.positive 4) S.hl) S.hr)
  pl := (div_lt_one (mul_pos (mul_pos (K.positive 4) S.hl) S.hr)).mpr S.small
  hc := (one_lt_div (mul_pos (mul_pos (upper_pos K 5) S.hl) S.hr)).mpr S.large
  cx := by
    have hl := S.hl
    have hr := S.hr
    have h₄ := K.positive 4
    have h₅ := upper_pos K 5
    apply le_trans (b := S.m / S.l)
    · field_simp
      linarith only [S.odd]
    · have h := S.even
      rw [← fixed] at h
      field_simp
      linarith only [h]
  prod := by
    have hl := S.hl
    have hr := S.hr
    have h₄ := K.positive 4
    field_simp
    exact K.ordered 0
  even := strict_gap S fixed
  hb := (one_le_div (K.positive 5)).mpr (K.ordered 5)
  odd := S.odd_gap
  tail := by
    have hl := S.hl
    have hr := S.hr
    have h₅ := upper_pos K 5
    have h₅' := K.positive 5
    field_simp
    exact K.ordered 1

end
end SPR.N5.FixedFourth
