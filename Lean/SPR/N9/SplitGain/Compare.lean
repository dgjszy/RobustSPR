import SPR.N9.SplitGain.Margins

/-!
# The lower bound from the two poles as a strict cross product
-/

namespace SPR.N9.SplitGain

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)


theorem compare (ha : L.a ≤ 2) :
    (L.u - L.ξ) * L.D₀ < (L.u - L.s) * L.T₀ := by
  have hs := L.relaxed
  have he :
      (L.ξ - L.r) * (L.v - L.m) - (L.v - L.ξ) * (L.u - L.r) =
      (L.u - L.r) * (1 + L.r) - (L.u - L.ξ) * (2 + L.a + L.w) := by
    rw [w,m,show L.u = L.a + 1 from L.stepEq]
    ring
  change (L.v - L.m) * (L.s * (L.s - L.c)) * (L.u - L.ξ) <
    ((L.ξ - L.r) * (L.v - L.m) - (L.v - L.ξ) * (L.u - L.r)) *
      ((L.u - L.s) * (L.s + L.r - L.c)) at hs
  rw [he] at hs
  have hm : L.β₀ * (L.s + L.r - L.c) < (L.s - L.c) * (L.r * L.β + L.β₀) := by
    linarith only [mul_lt_mul_of_pos_right L.short L.rp]
  have h₁ := mul_lt_mul_of_pos_right hs (add_pos (mul_pos L.rp L.βp) (L.β₀p ha))
  have h₂ := mul_lt_mul_of_pos_left hm (mul_pos (mul_pos L.vm_pos L.sp) (sub_pos.mpr L.ξu))
  apply lt_of_mul_lt_mul_right _ L.cost_pos.le
  rw [D₀,T₀]
  linarith only [h₁,h₂]

theorem T_gt (ha : L.a ≤ 2) : L.D₀ < L.T₀ := by
  have h₁ := mul_lt_mul_of_pos_right (sub_lt_sub_left L.ξs L.u) (L.D₀p ha)
  exact lt_of_mul_lt_mul_left (h₁.trans (L.compare ha)) (sub_pos.mpr L.su).le

theorem lower (ha : L.a ≤ 2) : L.J₀ < (L.ξ - L.c) * L.β * L.D₀ := by
  have h₀ : 1 - (L.c - L.a) = L.u - L.c := by linarith only [show L.u = L.a + 1 from L.stepEq]
  rw [J₀]
  linarith only [mul_lt_mul_of_pos_right L.width (L.D₀p ha),
    mul_lt_mul_of_pos_left (L.compare ha) L.βp,
    congrArg (fun x ↦ x * L.β * L.D₀) h₀]

theorem cξ (ha : L.a ≤ 2) : L.c < L.ξ :=
  sub_pos.mp (pos_of_mul_pos_left (pos_of_mul_pos_left ((L.J₀p ha).trans
    (L.lower ha)) (L.D₀p ha).le) L.βp.le)

theorem lower_ratio (ha : L.a ≤ 2) :
    (L.ξ - L.r) * L.J₀ <
      (L.ξ - L.c) * L.β * ((L.u - L.r) * L.D₀ - (L.u - L.s) * L.T₀) := by
  have h₀ : L.J₀ + (L.c - L.r) * L.β * L.D₀ <
      L.β * ((L.u - L.r) * L.D₀ - (L.u - L.s) * L.T₀) := by
    rw [J₀]
    have h₁ : L.a + 1 = L.u := L.stepEq.symm
    linarith only [mul_lt_mul_of_pos_right L.width (L.D₀p ha),
      congrArg (fun y ↦ y * L.β * L.D₀) h₁]
  linarith only [mul_lt_mul_of_pos_left h₀ (sub_pos.mpr (L.cξ ha)),
    mul_lt_mul_of_pos_left (L.lower ha) (sub_pos.mpr L.rc)]

end Frame

end
end SPR.N9.SplitGain

