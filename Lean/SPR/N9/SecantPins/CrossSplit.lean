import SPR.N9.SecantPins.CrossTerms

/-!
# The same contact divides the distance to the next true root
-/
namespace SPR.N9.SecantPins
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SPR.N8 Filter Set
open Fourth (Rate)
open Terminal.Frame
variable (C : Layout)

theorem gap_pos_k : 0 < fall C C.k C.x := falling C C.xk (vx C)

theorem split : ratioD C * fall C C.k C.x <
    travel C * ((C.k-C.v)*(excess C)^2/(4+(C.k-C.v)*excess C)) := by
  have hp := mul_lt_mul_of_pos_left (moving_upper C) (travel_pos C)
  have he : ratioD C + fall C C.k C.x < travel C * excess C := by
    unfold ratioD fall excess travel
    unfold travel at hp
    linarith only [hp]
  have h₁ := pow_le_pow_left₀ (add_pos (ratioD_pos C) (gap_pos_k C)).le he.le 2
  have hh : 0 < excess C := pos_of_mul_pos_right
    ((ratioD_pos C).trans (ratioD_upper C)) (travel_pos C).le
  have hk := sub_pos.mpr (vk C)
  have hb : (C.k-C.v) * fall C C.k C.x = C.k-C.v-travel C := by
    unfold travel
    linarith only [fall_eq C (vk C) C.x]
  have h₂ := mul_lt_mul_of_pos_right (ratioD_upper C)
    (mul_pos (gap_pos_k C) (mul_pos hk hh))
  have h₃ := congrArg (fun z => travel C * (excess C)^2 * z) hb
  rw [← mul_div_assoc,lt_div_iff₀ (add_pos (by norm_num) (mul_pos hk hh))]
  linarith only [h₁,h₂,h₃,sq_nonneg (ratioD C-fall C C.k C.x)]

theorem true_tilt : (C.H true).eval C.x < highH C * fall C C.k C.x := by
  have he : highH C * fall C C.k C.x =
      C.lead false true * ((C.k-C.ω)*(C.k-C.η)*(C.k-C.x)*(C.n-C.v)) := by
    unfold highH
    linear_combination
      -C.lead false true * (C.k-C.ω)*(C.k-C.η)*(C.n-C.v) * fall_eq C (vk C) C.x
  rw [he,C.Hminus,← neg_sub C.k C.x,← neg_sub C.n C.x]
  simp only [mul_neg,neg_mul,neg_neg]
  have h₁ := sub_pos.mpr (C.ωα.trans ((αv C).trans (vx C)))
  have h₂ := sub_pos.mpr (C.ηv.trans (vx C))
  have h₃ := sub_pos.mpr C.xk
  have h₄ := sub_pos.mpr (C.xk.trans (kn C))
  have h := (mul_lt_mul_of_pos_right (sub_lt_sub_right C.xk C.ω) h₂).trans
    (mul_lt_mul_of_pos_left (sub_lt_sub_right C.xk C.η)
      (h₁.trans (sub_lt_sub_right C.xk _)))
  have h' := mul_lt_mul_of_pos_right h h₃
  exact mul_lt_mul_of_pos_left ((mul_lt_mul_of_pos_right h' h₄).trans
    (mul_lt_mul_of_pos_left (sub_lt_sub_left (vx C) C.n)
      ((mul_pos (mul_pos h₁ h₂) h₃).trans h'))) (C.lead_pos _ _)

end
end SPR.N9.SecantPins
