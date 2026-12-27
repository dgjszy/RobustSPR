import SPR.N9.SecantPins.CommonTail

/-!
# Pay the displacement at the third root before testing the fourth
-/
namespace SPR.N9.SecantPins
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SPR.N8 Filter Set
open Fourth (Rate)
open Terminal.Frame
variable (C : Layout)

def unspent := rest C - span C * payP C
def commonCap := (baseB C + minimum C) * peak (baseA C) (unspent C)

theorem combined_charge :
    grow C C.a C.δ-baseA C + 2*(grow C C.b C.δ-(baseB C+minimum C)) +
      2*z C < unspent C := by
  have hh : reserve C < slack C := by
    rw [slack,lt_div_iff₀ C.zero_v]
    linarith only [sharper C]
  have h := mul_lt_mul_of_pos_left hh (span_pos C)
  have hp := mul_lt_mul_of_pos_left (paidP C) (span_pos C)
  rw [z_eq]
  unfold reserve slack span at h
  unfold eP P P₀ span at hp
  unfold unspent rest money minimum baseA baseB grow span
  linarith only [h,hp]

theorem remaining : 2*z C < unspent C := by
  have ha : baseA C < grow C C.a C.δ :=
    add_lt_add_right (mul_lt_mul_of_pos_left (lt_left (ρa C) (av C)) (span_pos C)) _
  linarith only [combined_charge C,min_lt C,ha]

theorem simultaneous : leftTerm C < commonCap C := by
  have hb := add_pos (bpos C) (min_pos C)
  have h := mul_lt_mul_of_pos_right (combined_charge C) hb
  have hi := mul_pos (sub_pos.mpr ((sorted C).trans
    (lt_add_of_pos_right _ (min_pos C)))) (sub_pos.mpr (min_lt C))
  have hj := mul_pos hb (sub_pos.mpr (min_lt C))
  have he : grow C C.a C.δ * grow C C.b C.δ <
      (baseB C+minimum C)*(baseA C+unspent C-2*z C) := by
    linarith only [h,hi,hj]
  apply (mul_lt_mul_of_pos_right he (positive C)).trans_le
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (clip (less_one C) (remaining C)) hb.le

/-- The price at γ is charged to the exact same pin p used at δ. -/
theorem shared : 0 < unspent C ∧ demand C * load C <
    pressure C * ((commonCap C)^2 * toEnd C C.y) := by
  have hp : 0 < leftTerm C := mul_pos (mul_pos
    (growing C (av C) (vδ C)) (growing C (bv C) (vδ C))) (positive C)
  refine ⟨(mul_pos two_pos (positive C)).trans (remaining C),?_⟩
  exact (at_load C).trans_le (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hp.le (simultaneous C).le 2) (end_pos C C.vy (yδ C)).le)
    (press_pos C).le)

open SPR.General Bands

/-- All projected conditions, including the common displacement, in one orientation. -/
theorem both_shared {K : Box 9} {b : ℝ[X]} {d : Pattern} (R : Realization K b d)
    (h : Relocate.direct d ∨ Relocate.reciprocal d) :
    ∃ B : Layout, Conditions B ∧ 0 < unspent B ∧ demand B * load B <
      pressure B * ((commonCap B)^2 * toEnd B B.y) := by
  obtain ⟨B,hB⟩ := both_conditions R h
  exact ⟨B,hB,shared B⟩

end
end SPR.N9.SecantPins
