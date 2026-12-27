import SPR.N9.BothValues.Shorten

/-!
# Cancel the quartic scale by a projective change of displacement
-/
namespace SPR.N9.BothValues
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SecantPins
open Terminal.Frame
variable (C : Layout)


def jump := (C.v-C.u)/l C 0
def slopeL := left C.π C.v - 1/C.v
def meanR := (right C.y C.v + 2*right C.δ C.v)/3 + 1/C.v

theorem jump_pos : 0 < jump C := div_pos (sub_pos.mpr C.uv) (lp C C.zero_u)
theorem slope_pos : 0 < slopeL C :=
  sub_pos.mpr (one_div_lt_one_div_of_lt (sub_pos.mpr (πv C)) (sub_lt_self _ (πpos C)))
theorem mean_pos : 0 < meanR C := add_pos (div_pos (add_pos (right_pos C.vy)
    (mul_pos two_pos (right_pos (vδ C)))) (by norm_num)) (one_div_pos.mpr C.zero_v)

theorem jump_eq : jump C * l C 0 = C.v-C.u := div_mul_cancel₀ _ (lp C C.zero_u).ne'

theorem l_step : l C C.π = (1-jump C*slopeL C)*l C 0 := by
  have ht := jump_eq C
  unfold l grow at ht
  unfold l grow slopeL
  simp only [TwoPrices.left,sub_zero] at ht ⊢
  linear_combination (1/(C.v-C.π)-1/C.v)*ht

theorem r_step (t : ℝ) : r C t = (1+jump C*(right t C.v + 1/C.v))*l C 0 := by
  have ht := jump_eq C
  unfold l grow at ht
  unfold r fall l grow
  simp only [TwoPrices.left,sub_zero] at ht ⊢
  linear_combination -(right t C.v+1/C.v)*ht

theorem small : 0 < 1-jump C*slopeL C :=
  pos_of_mul_pos_left ((lp C (πu C)).trans_eq (l_step C)) (lp C C.zero_u).le

private theorem mean {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x*y^2 ≤ ((x+2*y)/3)^3 := by
  linarith only [mul_nonneg (sq_nonneg (x-y))
    (show 0 ≤ x+8*y by positivity)]

theorem cube :
    r C C.y * (r C C.δ)^2 ≤ ((1+jump C*meanR C)*l C 0)^3 := by
  apply (mean (rp C C.vy) (rp C (vδ C))).trans
  rw [r_step,r_step,meanR]
  apply le_of_eq
  ring

theorem compact :
    1+jump C*(right C.d C.v+1/C.v) <
      (1-jump C*slopeL C)*(1+jump C*meanR C)^3*(1+jump C*(right C.Y C.v+1/C.v)) := by
  have hρ := earlier C (C.origin.trans (C.ωα.trans C.αρ))
    (C.ρη.trans C.ηu)
  have h₀ := lp C C.zero_u
  have hπ := lp C (πu C)
  have hh : 0 < r C C.y * (r C C.δ)^2 := mul_pos (rp C C.vy) (sq_pos_of_pos (rp C (vδ C)))
  have hs := mul_lt_mul_of_pos_of_nonneg' (mul_lt_mul_of_pos_right hρ hπ) (cube C)
    hh (mul_pos h₀ hπ).le
  have ht := cost C
  rw [bill,mul_assoc (l C C.ρ*l C C.π)] at ht
  have hw := ht.trans (mul_lt_mul_of_pos_right hs (rp C (vY C)))
  have h₁ : l C 0 < 1 := by
    rw [l_zero,div_lt_one C.zero_v]
    exact C.uv
  have hu := mul_lt_of_lt_one_left (mul_pos (mul_pos hπ (hh.trans_le (cube C))) (rp C (vY C))) h₁
  rw [r_step C C.Y,l_step] at hu
  rw [r_step C C.d,r_step C C.Y,l_step] at hw
  apply lt_of_mul_lt_mul_right _ (pow_pos h₀ 5).le
  linarith only [hw,hu]

end
end SPR.N9.BothValues
