import SPR.N9.SecantPins.Shorten

/-!
# The price of the first pole is strictly positive even for vanishing width coefficients
-/
namespace SPR.N9.SecantPins
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SPR.N8 Filter Set
open Fourth (Rate)
open Terminal.Frame
variable (C : Layout)

def prefactor :=
  pressure C * grow C C.ρ C.π * (C.v-C.π)^2 * fall C C.y C.π * fall C C.δ C.π ^ 2

def price := Real.sqrt (earlyDemand C * fall C C.k C.π / prefactor C)

theorem prefactor_pos : 0 < prefactor C := by
  have hr := (gp C).trans (gr_lt C (ρa C) (av C))
  exact mul_pos (mul_pos (mul_pos (mul_pos (press_pos C) hr)
    (sq_pos_of_pos (gap_pos C))) (reverse_pos C C.vy)) (sq_pos_of_pos (reverse_pos C (vδ C)))

theorem price_pos : 0 < price C := Real.sqrt_pos.mpr (div_pos
  (mul_pos (early_pos C) (reverse_pos C (vk C))) (prefactor_pos C))

theorem charge : price C < eB C := by
  have hr := gr_lt C (ρa C) (av C)
  have hp := reverse_gt C C.vy (yp C)
  have hq := reverse_gt C (vδ C) C.δq
  have h₁ := mul_le_mul_of_nonneg_left hr.le (press_pos C).le
  have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (grow C C.b C.π))
  have h₃ := mul_le_mul h₂ hp.le (reverse_pos C (vp C)).le
    (mul_nonneg (mul_pos (press_pos C) ((gp C).trans hr)).le (sq_nonneg _))
  have h₄ := mul_le_mul h₃ (pow_le_pow_left₀ (reverse_pos C (vq C)).le hq.le 2)
    (sq_nonneg _) (mul_nonneg (mul_nonneg (mul_pos (press_pos C)
      ((gp C).trans hr)).le (sq_nonneg _)) (reverse_pos C C.vy).le)
  have he : grow C C.b C.π = -(C.v-C.π)*eB C := by
    have hu : (C.v-C.π)*left C.π C.v = 1 := by
      rw [left,mul_one_div,div_self (gap_pos C).ne']
    unfold grow eB B₀ B
    linarith only [hu]
  have hm := (drop_two C).trans_le h₄
  rw [he] at hm
  rw [price,Real.sqrt_lt (show 0 ≤ _ from
    (div_pos (mul_pos (early_pos C) (reverse_pos C (vk C))) (prefactor_pos C)).le)
    (pos_b C).le,div_lt_iff₀ (prefactor_pos C)]
  unfold prefactor
  linarith only [hm]

end
end SPR.N9.SecantPins
