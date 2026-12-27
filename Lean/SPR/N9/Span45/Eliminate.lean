import SPR.N9.Span45.Gap

/-!
# A strict quadratic obstruction at the unused fraction of the budget
-/
namespace SPR.N9.Across45.Layout
noncomputable section

open Polynomial Normal Bands Ratio
variable (L : Layout)

private theorem slide {Y Z e D : ℝ} (hD : 0 < D) (hz : 0 < Z) (hze : Z < e)
    (hey : e < Y) (hy : Y < 1)
    (h : D * (Y - Z)^2 * (1 - e) < 4 * (2 + D) * Y * Z * (1 - Z)) :
    D * (Y-e)^2 < 4*(2+D)*Y*e := by
  have h₁ : (Y-e)*(1-Z) < (Y-Z)*(1-e) := by
    linarith only [mul_pos (sub_pos.mpr hze) (sub_pos.mpr hy)]
  have h₂ := mul_lt_mul' h₁.le (sub_lt_sub_left hze Y)
    (sub_pos.mpr hey).le (mul_pos (sub_pos.mpr (hze.trans hey)) (sub_pos.mpr (hey.trans hy)))
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr (hze.trans (hey.trans hy))).le
  have hh := hz.trans (hze.trans hey)
  linarith only [h,mul_lt_mul_of_pos_left h₂ hD,
    mul_lt_mul_of_pos_right hze (mul_pos (mul_pos (by positivity : 0 < 4*(2+D)) hh)
      (sub_pos.mpr (hze.trans (hey.trans hy))))]

theorem discriminant (h : L.rem < L.distance L.h) :
    L.right L.d * (L.distance L.h - L.rem)^2 <
      4*(2+L.right L.d)*L.distance L.h*L.rem := by
  have hk : L.k < L.h := by
    by_contra! hw
    have hm : L.right L.k ≤ L.right L.h := div_le_div_of_nonneg_left L.dl.le
      (sub_pos.mpr L.vh) (sub_le_sub_right hw L.v)
    exact (L.length_gap.trans h).not_ge (div_le_div_of_nonneg_right
      (sub_le_sub_left hm (L.right L.d)) (add_pos one_pos (L.rplus L.vd)).le)
  exact slide (L.rplus L.vd) (L.inside_gap (L.dx.trans L.xk)).1 L.length_gap h
    (L.inside_gap (L.dx.trans L.xh)).2 (L.scaled hk)

/-- In particular the coefficient is at most 6+8/D instead of 10+10/D. -/
theorem estimate :
    L.right L.d * L.distance L.h < (6*L.right L.d+8)*L.rem := by
  have hd := L.rplus L.vd
  have he := L.rem_pos
  rcases le_or_gt (L.distance L.h) L.rem with hl|hl
  · linarith only [mul_le_mul_of_nonneg_left hl hd.le,mul_pos hd he,he]
  apply lt_of_mul_lt_mul_left _ (L.inside_gap (L.dx.trans L.xh)).1.le
  linarith only [L.discriminant hl,mul_pos hd (sq_pos_of_pos he)]

end
end SPR.N9.Across45.Layout
