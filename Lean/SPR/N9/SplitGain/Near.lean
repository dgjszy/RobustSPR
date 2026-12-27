import SPR.N9.SplitGain.Compare

/-!
# The first polynomial test conflicts with the second mark
-/

namespace SPR.N9.SplitGain

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)


variable (b : Pin L.D 2 true)

theorem bill :
    (L.ξ - L.c) * L.s * L.β * (L.v - b.t) * (L.u - b.t) < L.C₀ * (L.v - L.a) * (L.s - b.t) := by
  have h₁ := mul_lt_mul_of_pos_right (L.gap b) L.βp
  have h₂ := mul_lt_mul_of_pos_right L.long
    (mul_pos (mul_pos (mul_pos L.rp (sub_pos.mpr L.rs)) L.va) (sub_pos.mpr (L.bs b)))
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr L.ru).le
  rw [C₀]
  linarith only [h₁,h₂]

theorem move_b (ha : L.a ≤ 2) :
    (L.s - b.t) * L.T₀ < (L.T₀ - L.D₀) * (L.u - b.t) := by
  have h₁ := mul_lt_mul_of_pos_right (sub_lt_sub_left (L.ξb b) L.u) (L.D₀p ha)
  linarith only [h₁.trans (L.compare ha)]

include b in
theorem near_cost (ha : L.a ≤ 2) :
    (L.ξ - L.c) * L.s * L.β * (L.u - L.s) * L.T₀ < L.C₀ * (L.T₀ - L.D₀) := by
  have h₁ : (L.v - L.a) * (L.u - L.s) < L.v - b.t := by
    have h₀ : L.u - L.a = 1 := by linarith only [show L.u = L.a + 1 from L.stepEq]
    have h₂ := mul_pos (sub_pos.mpr L.uv) (sub_pos.mpr (L.ab b))
    have h₃ := mul_lt_mul_of_pos_left (sub_lt_sub_left (L.bs b) L.u) L.va
    linarith only [h₂,h₃,congrArg (fun z ↦ z * (L.v - b.t)) h₀]
  have ht := L.T₀p ha
  have hb := sub_pos.mpr (L.bu b)
  have hp := mul_pos (mul_pos (sub_pos.mpr (L.cξ ha)) L.sp) L.βp
  apply lt_of_mul_lt_mul_right _ (mul_pos L.va hb).le
  linarith only [mul_lt_mul_of_pos_right h₁ (mul_pos (mul_pos hp hb) ht),
    mul_lt_mul_of_pos_right (L.bill b) ht,mul_lt_mul_of_pos_left
      (L.move_b b ha) (mul_pos L.C₀p L.va)]

include b in
theorem near_contradiction (ha : L.a ≤ 2)
    (he : L.C₀ * L.D₀ * (L.T₀ - L.D₀) ≤ L.s * (L.u - L.s) * L.J₀ * L.T₀) : False := by
  have h₁ := mul_lt_mul_of_pos_right (L.near_cost b ha) (L.D₀p ha)
  have h₂ := mul_lt_mul_of_pos_right (L.lower ha)
    (mul_pos (mul_pos L.sp (sub_pos.mpr L.su)) (L.T₀p ha))
  linarith only [he,h₁,h₂]

end Frame

end
end SPR.N9.SplitGain

