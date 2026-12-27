import SPR.N9.SixthSlope.Distance

/-!
# Concentration of two positive ratios without optimizing over the early roots
-/
namespace SPR.N9.LastSeven.Scalar
noncomputable section

open Polynomial
variable {D p y P X Y R : ℝ}

def phi (y z : ℝ) := y*(z-1)/(1+y*z)

theorem mono (hy : 0 < y) (hx : 0 < X) (h : X < Y) : phi y X < phi y Y := by
  have hY := hx.trans h
  unfold phi
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_pos (mul_pos hy (show 0 < 1+y by positivity)) (sub_pos.mpr h)]

theorem slide (hy : 0 < y) (hp : y*P < 1) (hX : 0 < X) (hY : 0 < Y)
    (hx : X < P) (hz : Y < P) (he : X*Y ≤ P*R) :
    phi y X + phi y Y < phi y P + phi y R := by
  have hP := hX.trans hx
  have hm : X*Y/P ≤ R := (div_le_iff₀ hP).mpr (by rwa [mul_comm R])
  have hk := div_pos (mul_pos hX hY) hP
  have hh : phi y (X*Y/P) ≤ phi y R := by
    rcases hm.eq_or_lt with h|h
    · exact (congrArg (phi y) h).le
    exact (mono hy hk h).le
  apply lt_of_lt_of_le _ (add_le_add_right hh (phi y P))
  have ht : 0 < 1-y^2*X*Y := by
    rw [show y^2*X*Y = (y*X)*(y*Y) by ring]
    exact sub_pos.mpr (mul_lt_one_of_nonneg_of_lt_one_left
      (by positivity) ((mul_lt_mul_of_pos_left hx hy).trans hp)
      ((mul_lt_mul_of_pos_left hz hy).trans hp).le)
  have ha : phi y P + phi y (X*Y/P) - (phi y X + phi y Y) =
      y*(1+y)*(P-X)*(P-Y)*(1-y^2*X*Y) /
      ((1+y*P)*(1+y*X)*(1+y*Y)*(P+y*X*Y)) := by
    unfold phi
    field_simp
    ring
  rw [← sub_pos,ha]
  have h₁ := sub_pos.mpr hx
  have h₂ := sub_pos.mpr hz
  positivity

end
end SPR.N9.LastSeven.Scalar
