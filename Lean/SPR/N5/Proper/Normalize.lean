import SPR.N5.Proper.Data
import SPR.N5.Proper.Adjusted

/-!
# Closing the two exterior gaps of the quintic

The two contacts are at the adjusted cuts l and r. Normalization
uses l for the squared frequency and one positive unit per axis.
-/

namespace SPR.N5.Proper.Cuts

open General General.WideBoxes

noncomputable section

variable {K : RawBox 5} (S : Cuts K)

theorem lr : S.l < S.r := S.lm.trans S.mr
theorem hr : 0 < S.r := S.hl.trans S.lr

/-- The lower even edge is negative at l and positive at r. -/
theorem small : K.lower 0 < K.lower 4 * S.l * S.r := by
  have he := ((ordered K S.hl.le).1.trans_lt S.eu_neg)
  have he' := S.el_pos
  unfold el edge at he he'
  apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr S.lr.le)
  linarith only [mul_neg_of_neg_of_pos he S.hr, mul_pos he' S.hl]

/-- The upper odd edge is positive at l and negative at r. -/
theorem large : K.upper 5 * S.l * S.r < K.upper 1 := by
  have hj := S.jl_pos.trans_le (ordered K S.hl.le).2
  have hj' := S.ju_neg
  unfold ju edge at hj hj'
  apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr S.lr.le)
  linarith only [mul_pos hj S.hr, mul_neg_of_neg_of_pos hj' S.hl]

theorem even_gap :
    K.upper 4 / K.lower 4 * (1 + K.upper 0 / (K.upper 4 * S.l^2)) ≤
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

theorem odd_gap :
    K.upper 5 / K.lower 5 * (K.upper 1 / (K.upper 5 * S.l * S.r) + S.r / S.l) ≤
      1 + K.lower 1 / (K.lower 5 * S.l^2) := by
  have hl := S.hl
  have hr := S.hr
  have h₁ := S.ju_neg
  have h₂ := S.jl_pos
  have h₃ := K.positive 5
  have h₄ := upper_pos K 5
  simp only [ju, jl, edge] at h₁ h₂
  field_simp
  linarith only [mul_neg_of_neg_of_pos h₁ hl, mul_pos h₂ hr,
    mul_le_mul_of_nonneg_right (K.ordered 3) (mul_pos hl hr).le]

/-- The normalized data, with all interval order constraints recovered. -/
def frame (fixed : K.lower 0 = K.upper 0) : Frame where
  p := K.lower 0 / (K.lower 4 * S.l * S.r)
  c := K.upper 1 / (K.upper 5 * S.l * S.r)
  x := K.upper 0 / (K.upper 4 * S.l^2)
  z := S.r / S.l
  q := K.lower 1 / (K.lower 5 * S.l^2)
  A := K.upper 4 / K.lower 4
  B := K.upper 5 / K.lower 5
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
  xz := by
    have hl := S.hl
    have h₄ := upper_pos K 4
    field_simp
    linarith only [S.small, fixed, mul_le_mul_of_nonneg_right (K.ordered 4)
      (mul_pos S.hl S.hr).le]
  ha := (one_le_div (K.positive 4)).mpr (K.ordered 4)
  hb := (one_le_div (K.positive 5)).mpr (K.ordered 5)
  fixed := by
    have hl := S.hl
    have hr := S.hr
    have h₄ := upper_pos K 4
    have h₄' := K.positive 4
    rw [fixed]
    field_simp
  even := S.even_gap
  odd := S.odd_gap
  last := by
    have hl := S.hl
    have hr := S.hr
    have h₅ := upper_pos K 5
    have h₅' := K.positive 5
    field_simp
    exact K.ordered 1

end
end SPR.N5.Proper.Cuts
