import SPR.N9.Twin.Log

/-!
# The actual second comparison is a linear bound on the product of the endpoints
-/
namespace SPR.N9.Twin
noncomputable section

open RatioCost
namespace PanelPrice
variable (P : Panel)

theorem front_lt (h : 0 < low P) :
    P.G * (P.D - P.G) * (1 - P.F) * front P P.F <
      P.F * (P.D - P.F) * (1 - P.G) * front P P.G := by
  have hd := sub_pos.mpr ((gf P).trans P.fd)
  have h₁ := mul_lt_mul_of_pos_left (combination P)
    (mul_pos (mul_pos P.gp hd) (sub_pos.mpr P.f1))
  exact h₁.trans (by
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right (raw P h) (one_pos.trans (front_gt P)))

theorem small (h : 0 < low P) : 0 < 1 - price P * P.H := by
  have hf := (gf P)
  have hh : (P.D - P.F) * (1 - P.G) < (P.D - P.G) * (1 - P.F) := by
    linarith only [mul_pos (sub_pos.mpr hf) (sub_pos.mpr P.d1)]
  have ht : P.G * front P P.F < P.F * front P P.G := by
    have hm := sub_pos.mpr (hf.trans P.fd)
    apply lt_of_mul_lt_mul_right _ (mul_pos hm (sub_pos.mpr P.f1)).le
    linarith only [front_lt P h,mul_lt_mul_of_pos_left hh (mul_pos P.fp
      (one_pos.trans (front_gt P)))]
  apply pos_of_mul_pos_right _ (sub_pos.mpr hf).le
  unfold front at ht
  linarith only [ht]

theorem product (h : 0 < low P) :
    (1 - P.D) * (1 - price P * P.H + price P * P.G * P.F) <
      (1 - P.G) * (1 - P.F) * (1 - price P * P.H) := by
  have ht := front_lt P h
  unfold front at ht
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr (gf P)).le
  linarith only [ht]

end PanelPrice

end
end SPR.N9.Twin
