import SPR.N9.SplitGain.Near

/-!
# The two-thirds theorem on a physical 123 prefix with positive gain
-/

namespace SPR.N9.SplitGain

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)


variable (b : Pin L.D 2 true)
include b

theorem far_cost (ha : L.a ≤ 2) :
    (L.ξ - L.c) * L.s * L.β * (L.s - L.c) * (L.u - L.r) * (L.v - L.r) <
      L.C₀ * (L.v - L.a) * (L.c - L.r) * (L.ξ - L.r) := by
  have hp := mul_pos (mul_pos (sub_pos.mpr (L.cξ ha)) L.sp) L.βp
  have h₁ := mul_lt_mul (sub_lt_sub_left (L.bs b) L.v)
    (sub_lt_sub_left (L.bs b) L.u).le (sub_pos.mpr L.su) (sub_pos.mpr (L.bv b)).le
  have h₂ := mul_lt_mul_of_pos_left (sub_lt_sub_left (L.ξb b) L.s) (mul_pos L.C₀p L.va)
  have he : (L.ξ - L.c) * L.s * L.β * (L.v - L.s) * (L.u - L.s) < L.C₀ * (L.v - L.a) *
      (L.s - L.ξ) := by
    linarith only [mul_lt_mul_of_pos_left h₁ hp,L.bill b,h₂]
  have hu := sub_pos.mpr L.su
  have hv := sub_pos.mpr L.sv
  have hx := mul_pos (mul_pos (sub_pos.mpr L.cs) (sub_pos.mpr L.ru)) (sub_pos.mpr L.rv)
  apply lt_of_mul_lt_mul_right _ (mul_pos hu hv).le
  linarith only [mul_lt_mul_of_pos_right he hx,
    mul_lt_mul_of_pos_left L.root_product (mul_pos L.C₀p L.va)]

theorem far (ha : L.a ≤ 2) :
    (L.ξ - L.c) * L.s * L.β * L.β₀ * (L.v - L.r) < L.C₀ * (L.v - L.a) ^ 2 * L.m * (L.ξ - L.r) := by
  have hp := mul_pos (mul_pos (sub_pos.mpr (L.cξ ha)) L.sp) L.βp
  have h₁ := mul_lt_mul_of_pos_right (L.far_cost b ha) L.βp
  have h₂ := mul_lt_mul_of_pos_left L.short
    (mul_pos (mul_pos hp (sub_pos.mpr L.ru)) (sub_pos.mpr L.rv))
  have h₃ := mul_lt_mul_of_pos_left L.long
    (mul_pos (mul_pos L.C₀p L.va) (sub_pos.mpr L.rξ))
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr L.ru).le
  linarith only [h₁,h₂,h₃]

theorem far_contradiction (ha : L.a ≤ 2)
    (he : L.C₀ * (L.v - L.a) ^ 2 * L.m * ((L.u - L.r) * L.D₀ - (L.u - L.s) * L.T₀) ≤
      L.s * L.β₀ * L.J₀ * (L.v - L.r)) : False := by
  have hp := mul_pos (sub_pos.mpr (L.cξ ha)) L.βp
  have h₁ := mul_lt_mul_of_pos_right (L.far b ha) (L.J₀p ha)
  have h₂ := mul_lt_mul_of_pos_right (L.lower_ratio ha)
    (mul_pos (mul_pos L.C₀p (pow_pos L.va 2)) L.mp)
  linarith only [mul_le_mul_of_nonneg_left he hp.le,h₁,h₂]

/-- After scaling the first to third displacement to one. -/
theorem threshold : 2 < L.a := by
  by_contra! ha
  exact (L.static ha).2.elim (L.near_contradiction b ha) (L.far_contradiction b ha)

/-- Invariant under a positive scaling of the frequency coordinate. -/
theorem two_thirds : 2 * L.u < 3 * L.a := by
  linarith only [L.threshold b,show L.u = L.a + 1 from L.stepEq]

end Frame

end
end SPR.N9.SplitGain

