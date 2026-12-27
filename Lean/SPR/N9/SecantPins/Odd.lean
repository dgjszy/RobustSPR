import SPR.N9.SecantPins.Remote

/-!
# Compare the two readings of the odd component, retaining the common scale
-/
namespace SPR.N9.SecantPins
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SPR.N8 Filter Set
open Fourth (Rate)
open Terminal.Frame
variable (C : Layout)

theorem end_fall {x : ℝ} (hx : C.v < x) :
    fall C x C.δ = -toEnd C x := by
  have hp := sub_pos.mpr hx
  unfold fall toEnd TwoPrices.right
  field_simp
  ring

theorem odd : C.Vw.eval C.δ =
    C.Vw.eval C.v * (grow C C.c C.δ * toEnd C C.d * toEnd C C.j) := by
  rw [C.low,C.low,← grow_eq C (cv C) C.δ,← fall_eq C C.vd C.δ,
    ← fall_eq C (vj C) C.δ,end_fall C C.vd,end_fall C (vj C)]
  ring

theorem Fzero : (C.F true).eval C.δ = 0 := by simp [C.Fplus]

theorem Hδ : 0 < (C.H false).eval C.δ := by
  have hx := (ξu C).trans (C.uv.trans (vδ C))
  rw [C.Hplus]
  exact mul_pos (C.lead_pos _ _) (mul_pos (mul_pos
    (mul_pos (δpos C) (sub_pos.mpr hx)) (sub_pos.mpr (C.Kv.trans (vδ C))))
    (sub_pos.mpr C.Nδ))

theorem Hv : 0 < -(C.H false).eval C.v := by
  rw [neg_pos,C.Hplus]
  exact mul_neg_of_pos_of_neg (C.lead_pos _ _) (mul_neg_of_pos_of_neg (mul_pos
    (mul_pos C.zero_v (sub_pos.mpr ((ξu C).trans C.uv))) (sub_pos.mpr C.Kv))
    (sub_neg.mpr (vN C)))

theorem Fv_pos : 0 < (C.F false).eval C.v := by
  rw [C.Fminus]
  exact mul_pos (C.lead_pos _ _) (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
    (mul_pos (sub_pos.mpr ((αu C).trans C.uv)) (sub_pos.mpr (iv C)))
    (sub_neg.mpr (vY C))) (sub_neg.mpr (vO C)))

end
end SPR.N9.SecantPins
