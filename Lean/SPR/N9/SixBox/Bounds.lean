import SPR.N9.SixBox.Basics

/-!
# Use the upper and lower positions without the former clamp optimization
-/
namespace SPR.N9.SixBox
noncomputable section

namespace Point
variable (P : Point)
def first (w : ℝ) := w / (1 + P.g * w)

theorem first_mono {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) : P.first x ≤ P.first y := by
  have hp := hx.trans hy
  have := P.gp
  unfold first
  field_simp
  linarith only [hy]

theorem rest_mono {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    x - P.first x ≤ y - P.first y := by
  have hp := hx.trans hy
  have := P.gp
  unfold first
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hy)
    (show 0 ≤ P.g * x + P.g * y + P.g ^ 2 * x * y by positivity)]

variable (w : P.Tests)
include w

theorem p1 : P.p < 1 := by
  have hd := add_pos one_pos P.ek
  refine w.direct.trans ((div_lt_one hd).mpr ?_)
  unfold e
  linarith only [P.zs,P.eb]

theorem p_bound {y : ℝ} (hy : P.x ≤ y) :
    P.p ≤ (y + P.Z) / (1 + (y - P.η)) := by
  have hx := P.eb.trans (P.bx.trans_le hy)
  have ha := (lt_div_iff₀ (add_pos one_pos P.ek)).mp w.direct
  unfold e at ha
  rw [le_div_iff₀ (add_pos one_pos (sub_pos.mpr hx))]
  linarith only [ha,mul_le_of_le_one_left (sub_nonneg.mpr hy) (P.p1 w).le]
end Point

end
end SPR.N9.SixBox
