import SPR.N9.FifthCut.Cases

/-!
# An open cubic test using only polynomial signs
-/
namespace SPR.N9.CubicCut
noncomputable section

open SPR.N8

def curve (h j x : ℝ) := x^3-3*h*x+j

/-- The square test deliberately excludes a tangent double zero. -/
def signs (b h j : ℝ) := 0 < h ∧ (b < 0 ∨ b^2 < h) ∧ j^2 < 4*h^3

theorem fall {h j b y : ℝ} (hb : 0 < curve h j b) (hy : curve h j y < 0)
    (ht : b < y) : b^2 < 4*h ∧ y^2 < 4*h := by
  have hu : y^2+y*b+b^2 < 3*h := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr ht).le
    unfold curve at hb hy
    linarith only [hb,hy]
  constructor
  · linarith only [hu,sq_nonneg (2*y+b)]
  · linarith only [hu,sq_nonneg (2*b+y)]

theorem cap {h j b : ℝ} (hb : 0 < curve h j b) (hx : b < 2*Real.sqrt h)
    (hh : 0 < h) : 0 < j+2*h*Real.sqrt h := by
  apply lt_of_lt_of_le hb
  have he := Real.sq_sqrt hh.le
  have hu := mul_nonneg (sq_nonneg (b+Real.sqrt h)) (sub_pos.mpr hx).le
  unfold curve
  linear_combination hu + 3*b*he + 2*Real.sqrt h*he

theorem low {h j y : ℝ} (hy : curve h j y < 0) (hx : -2*Real.sqrt h < y)
    (hh : 0 < h) : j-2*h*Real.sqrt h < 0 := by
  apply lt_of_le_of_lt _ hy
  have he := Real.sq_sqrt hh.le
  have hu := mul_nonneg (sq_nonneg (y-Real.sqrt h)) (sub_pos.mpr hx).le
  unfold curve
  linear_combination hu - 3*y*he + 2*Real.sqrt h*he

end
end SPR.N9.CubicCut
