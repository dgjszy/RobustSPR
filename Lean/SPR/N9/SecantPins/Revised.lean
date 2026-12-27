import SPR.N9.SecantPins.Force

/-!
# A single bound using the interior equality, the original derivative and both pole values
-/
namespace SPR.N9.SecantPins
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SPR.N8 Filter Set
open Fourth (Rate)
open Terminal.Frame
variable (C : Layout)

def load := C.δ/C.v * revised C

theorem at_load :
    demand C * load C < pressure C * ((leftTerm C)^2 * toEnd C C.y) := by
  have hp := end_pos C (vp C) (pδ C)
  have hc : C.δ/C.v < grow C C.c C.δ := by
    have h := grow_eq C (cv C) C.δ
    have he := mul_pos (span_pos C) (C.origin.trans (C.ωα.trans (C.αρ.trans C.ρc)))
    unfold span at he
    rw [div_lt_iff₀ C.zero_v]
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr (cv C)).le
    linarith only [he,congrArg (fun t => t*C.v) h]
  have hd := revised_lt C
  have hj := before C (vj C) C.jp
  have hu := growing C (cv C) (vδ C)
  have hm : load C * toEnd C C.p <
      grow C C.c C.δ * toEnd C C.d * toEnd C C.j :=
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hc (revised_pos C)) hp).trans
      ((mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hd hu) hp).trans
        (mul_lt_mul_of_pos_left hj (mul_pos hu ((revised_pos C).trans hd))))
  have h₁ := mul_lt_mul_of_pos_left hm (need_pos C)
  rw [← end_eq] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (before C C.vy (yp C)).le
    (mul_nonneg (press_pos C).le (sq_nonneg (leftTerm C)))
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ hp.le]

/-- Only the two true axes and v, y occur in this strengthening of the terminal bound. -/
theorem improved : demand C * load C <
    pressure C * ((jointCap C)^2 * toEnd C C.y) := by
  have hp : 0 < leftTerm C := mul_pos (mul_pos
    (growing C (av C) (vδ C)) (growing C (bv C) (vδ C))) (positive C)
  exact (at_load C).trans_le (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hp.le (joint_limit C).le 2) (end_pos C C.vy (yδ C)).le)
    (press_pos C).le)

end
end SPR.N9.SecantPins
