import SPR.N9.SecantPins.Bill

/-!
# Simultaneous charge for the two true upper roots
-/
namespace SPR.N9.SecantPins
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SPR.N8 Filter Set
open Fourth (Rate)
open Terminal.Frame
variable (C : Layout)

def minimum := span C * price C
def rest := money C - 2 * minimum C
def jointCap := (baseB C + minimum C) * peak (baseA C) (rest C)

theorem min_pos : 0 < minimum C := mul_pos (span_pos C) (price_pos C)
theorem min_lt : baseB C + minimum C < grow C C.b C.δ := by
  have h := mul_lt_mul_of_pos_left (charge C) (span_pos C)
  unfold baseB minimum grow eB B₀ B span at *
  linarith only [h]

theorem saved : 2 * z C < rest C := by
  have ha : baseA C < grow C C.a C.δ :=
    add_lt_add_right (mul_lt_mul_of_pos_left (lt_left (ρa C) (av C)) (span_pos C)) _
  unfold rest
  linarith only [min_lt C,amount C,ha]

theorem joint_limit : leftTerm C < jointCap C := by
  have hb := add_pos (bpos C) (min_pos C)
  have h := mul_lt_mul_of_pos_right (amount C) hb
  have hi := mul_pos (sub_pos.mpr ((sorted C).trans
    (lt_add_of_pos_right _ (min_pos C)))) (sub_pos.mpr (min_lt C))
  have hj := mul_pos hb (sub_pos.mpr (min_lt C))
  have he : grow C C.a C.δ * grow C C.b C.δ <
      (baseB C+minimum C)*(baseA C+rest C-2*z C) := by
    unfold rest
    linarith only [h,hi,hj]
  apply (mul_lt_mul_of_pos_right he (positive C)).trans_le
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (clip (less_one C) (saved C)) hb.le

/-- Two evaluations of the identical four-contact square, normalized at v.
Only two pins and the original true axes enter the final inequalities. -/
theorem joint :
    0 < rest C ∧ demand C * remote C <
      pressure C * ((jointCap C)^2 * toEnd C C.y) := by
  have hp : 0 < leftTerm C := mul_pos (mul_pos
    (growing C (av C) (vδ C)) (growing C (bv C) (vδ C))) (positive C)
  refine ⟨(mul_pos two_pos (positive C)).trans (saved C),(at_end C).trans_le ?_⟩
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hp.le (joint_limit C).le 2) (end_pos C C.vy (yδ C)).le)
    (press_pos C).le

end
end SPR.N9.SecantPins
