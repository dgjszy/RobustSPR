import SPR.N9.RentDrop.Ratio

/-!
# Four interlaced positions in one ratio coordinate

In each group the logarithmic drop is a sum of two interval lengths.
At the other endpoint the lengths are taken in reciprocal coordinates.
-/
namespace SPR.N9.SlopeDrop
noncomputable section

/-- Bounds for a single axis with gain ratio D and scaled rates M,N. -/
structure Group (g D M N : ℝ) : Prop where
  more : 1 < D
  first : 0 < M
  last : 0 < N
  left : D < 1 + g * M
  right : g < D * (g - N)
  strict : (D - 1) ^ 2 < D * M * N

theorem ladder_closed {x y u v g : ℝ}
    (hv : 0 < v) (hu : v < u) (hy : u < y) (hx : y < x) (hg : x ≤ g) :
    Group g (x * u / (y * v)) (1 / y - 1 / x + (1 / v - 1 / u))
      (x - y + (u - v)) := by
  have pu := hv.trans hu
  have py := pu.trans hy
  have px := py.trans hx
  have pm := add_pos (sub_pos.mpr (one_div_lt_one_div_of_lt py hx))
    (sub_pos.mpr (one_div_lt_one_div_of_lt hv hu))
  have pn := add_pos (sub_pos.mpr hx) (sub_pos.mpr hu)
  have pd := one_lt_div (mul_pos py hv) |>.mpr (mul_lt_mul hx hu.le hv px.le)
  refine ⟨pd,pm,pn,?_,?_,?_⟩
  · have h : x * u / (y * v) <
        1 + x * (1 / y - 1 / x + (1 / v - 1 / u)) := by
      field_simp
      linarith only [mul_pos px (mul_pos (sub_pos.mpr hy) (sub_pos.mpr hu))]
    exact h.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_right hg pm.le))
  · have h : x < x * u / (y * v) * (x - (x - y + (u - v))) := by
      field_simp
      linarith only [mul_pos (sub_pos.mpr hu) (sub_pos.mpr hy)]
    linarith only [h,mul_nonneg (sub_nonneg.mpr hg) (sub_pos.mpr pd).le]
  field_simp
  linarith only [mul_pos (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hu))
    (mul_pos (sub_pos.mpr (hu.trans (hy.trans hx))) (sub_pos.mpr hy))]

theorem ladder {x y u v g : ℝ}
    (hv : 0 < v) (hu : v < u) (hy : u < y) (hx : y < x) (hg : x < g) :
    Group g (x * u / (y * v)) (1 / y - 1 / x + (1 / v - 1 / u))
      (x - y + (u - v)) :=
  ladder_closed hv hu hy hx hg.le

end
end SPR.N9.SlopeDrop
