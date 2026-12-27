import SPR.N9.BothValues.Quartic

/-!
# One contact slope and the true-axis value at k
-/
namespace SPR.N9.BothValues
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SecantPins
open Terminal.Frame
variable (C : Layout)


def priceK := (D C+left C.ρ C.v)*(D C+B C)*(D C-right C.γ C.v)*(D C-Q C)

theorem full_k :
    D C ^ 4 * (C.F true).eval C.k = (C.F true).eval C.v * priceK C := by
  have h := sub_pos.mpr (vk C)
  have g_eq (t : ℝ) : D C * grow C t C.k = D C + left t C.v := by
    unfold D TwoPrices.right grow
    field_simp
  have f_eq (t : ℝ) : D C * fall C t C.k = D C - right t C.v := by
    unfold D fall TwoPrices.right
    field_simp
  rw [Fprop C C.k,priceK,B,TwoPrices.Band.Q,← g_eq,← g_eq,← f_eq,← f_eq]
  ring

theorem positive_k : 0 < (C.F false).eval C.k := by
  rw [C.Fminus]
  exact mul_pos (C.lead_pos _ _) (mul_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr ((αv C).trans (vk C)))
      (sub_pos.mpr C.ik)) (sub_neg.mpr C.kY)) (sub_neg.mpr (kO C)))

theorem upper_k :
    (unit C-loss C)*unit C ^ 3*(1-fraction C) < priceK C := by
  have h := shifted_width C
  rw [second_width,even_diff] at h
  apply lt_of_mul_lt_mul_left _ (Fv C).le
  linarith only [h,full_k C,mul_pos (pow_pos (Dpos C) 4) (positive_k C)]

theorem slope_first :
    (D C+left C.ρ C.v)*span C ^ 2 < unit C*((1-fraction C)*(P C+B C)*(P C-right C.O C.v)) := by
  have h : left C.η C.v < B C := lt_left (C.ηξ.trans C.ξπ) (πv C)
  have h₁ : (D C+left C.ρ C.v)*span C < unit C*(P C+left C.ρ C.v) := by
    have hs : span C = P C+Z C := rfl
    have hu : unit C = D C+Z C := rfl
    rw [hs,hu]
    have hr : Z C < left C.ρ C.v := sub_pos.mp (rise_pos C (ρ_pos C) (ρv C))
    linarith only [mul_pos (sub_pos.mpr (pk C)) (sub_pos.mpr hr)]
  have h₂ : (P C+left C.ρ C.v)*span C <
      (1-fraction C)*(P C+B C)*(P C-right C.O C.v) := by
    linarith only [available C,mul_lt_mul_of_pos_right h
      (mul_pos (residual C) (sub_pos.mpr (o_lt C)))]
  linarith only [mul_lt_mul_of_pos_left h₂ (unit_pos C),mul_lt_mul_of_pos_right h₁ (span_pos C)]

end
end SPR.N9.BothValues
