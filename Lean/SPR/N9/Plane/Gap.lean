import SPR.N9.Plane.Ends

/-!
# A common order for the secant and the first slope
-/
namespace SPR.N9.Plane
noncomputable section

namespace Data
variable (P : Data)

/-- Increase the gap and lower the initial point. -/
structure Gap (Z C : ℝ) : Prop where
  low : Z ≤ P.z
  high : P.c - P.z ≤ C - Z

theorem line_gap {Z C m : ℝ} (hz : Z ≤ P.z) (hm : m ≤ 1)
    (hc : P.c ≤ C + m * (P.z - Z)) : P.Gap Z C := by
  exact ⟨hz,by linarith only [hc,mul_le_of_le_one_left (sub_nonneg.mpr hz) hm]⟩

def cheap (w r Z C : ℝ) :=
  P.G * (Z + r) * (P.limit w + r) < P.Y * (C + r) * (P.p + r)

namespace Gap
variable {P} {Z C : ℝ} (h : P.Gap Z C)
include h

theorem pos : Z < C := sub_pos.mp ((sub_pos.mpr P.zc).trans_le h.high)

theorem cross {r : ℝ} (hr : 0 ≤ Z + r) :
    (Z + r) * (P.c + r) ≤ (P.z + r) * (C + r) := by
  linarith only [mul_le_mul_of_nonneg_right h.high hr,
    mul_nonneg (sub_nonneg.mpr h.low) (sub_nonneg.mpr h.pos.le)]

theorem price {r w : ℝ} (hz : 0 < Z) (hr : 0 ≤ r) (ha : P.affordable w r) :
    P.cheap w r Z C := by
  have h₁ := mul_lt_mul_of_pos_right ha (add_pos_of_pos_of_nonneg hz hr)
  have h₂ := mul_le_mul_of_nonneg_left (h.cross (add_nonneg hz.le hr))
    (mul_pos P.Yp (add_pos_of_pos_of_nonneg P.pp hr)).le
  apply lt_of_mul_lt_mul_right _ (add_pos_of_pos_of_nonneg P.zp hr).le
  linarith only [h₁,h₂]

theorem slope {x y : ℝ} (hx : 0 ≤ Z + x) (hy : 0 < Z + y) :
    (P.c - P.z) * (C + x) * (Z + y) ≤ (C - Z) * (P.c + x) * (P.z + y) := by
  have he : (P.c - P.z) * (C + x) ≤ (C - Z) * (P.c + x) := by
    linarith only [h.cross hx]
  have hc : 0 < P.c + x := by linarith only [hx,h.low,P.zc]
  exact mul_le_mul he (add_le_add_left h.low y) hy.le (mul_pos (sub_pos.mpr h.pos) hc).le
end Gap
end Data

end
end SPR.N9.Plane
