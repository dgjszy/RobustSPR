import SPR.N9.BodyTangent.Scales

/-!
# A scalar obstruction to a supporting tangent

The same width supplies the slope e and the remainder at the earlier
pin. The only use of the exponent cutoff is in the factor 3/2.
-/
namespace SPR.N9.BodyTangent
noncomputable section
variable {A B r e R a b w : ℝ}

def pay (A B e R : ℝ) :=
  A * (B + 1) * (1 - e * R) > e * (3 / 2 + max (A - B) 0)

theorem linear_loss (hr : 0 < r) (he : 0 ≤ e) (ha : 1 - e * r ≤ w)
    (hb : w ≤ 1) (A B : ℝ) :
    (B - A) * (w - 1) ≤ e * r * max (A - B) 0 := by
  rcases le_total A B with h|h
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr h) (sub_nonpos.mpr hb)) (mul_nonneg
        (mul_nonneg he hr.le) (le_max_right _ _))
  rw [max_eq_left (sub_nonneg.mpr h)]
  linarith only [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr h)]

theorem margin (hr : 0 < r) (hs : r ≤ R) (he : 0 ≤ e)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hw : 0 ≤ w) (hp : 0 ≤ a)
    (h₁ : a ≤ 1 - A * r - A * r ^ 2) (h₂ : b ≤ 1 + B * r)
    (hw₁ : 1 - e * r ≤ w) (hw₂ : w ≤ 1)
    (hw₃ : w ≤ 1 - e * r + 3 / 2 * e * r ^ 2)
    (h : pay A B e R) :
    a * b * w < 1 + (B - A - e) * r := by
  have h₃ : a * b ≤ 1 + (B - A) * r - A * (B + 1) * r ^ 2 := by
    have he' := mul_le_mul_of_nonneg_left h₂ hp
    have he'' := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 1 + B * r by positivity)
    linarith only [he',he'',show 0 ≤ A * B * r ^ 3 by positivity]
  have hf : 1 - e * R ≤ w :=
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hs he) _).trans hw₁
  have h₄ := mul_le_mul_of_nonneg_right h₃ hw
  have h₅ := mul_le_mul_of_nonneg_left (linear_loss hr he hw₁ hw₂ A B) hr.le
  have hk := mul_le_mul_of_nonneg_left hf (show 0 ≤ A * (B + 1) by positivity)
  have h₆ := mul_lt_mul_of_pos_right (lt_of_lt_of_le h hk) (sq_pos_of_pos hr)
  linarith only [h₄,h₅,h₆,hw₃]

end
end SPR.N9.BodyTangent
