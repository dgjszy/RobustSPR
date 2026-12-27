import SPR.N9.SecantPins.CrossSplit

/-!
# Two upper bounds on the product at the opposite zero
-/
namespace SPR.N9.SecantPins
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SPR.N8 Filter Set
open Fourth (Rate)
open Terminal.Frame
variable (C : Layout)

def capacity := min (excess C) ((C.k-C.v)*(excess C)^2/(4+(C.k-C.v)*excess C))

theorem paid_cross : ratioD C * (C.H true).eval C.x <
    travel C * capacity C * highH C := by
  have h := (true_high C).1
  have h' := h.trans (true_high C).2
  have hp := (ratioD_pos C).trans (ratioD_upper C)
  unfold capacity
  rcases min_choice (excess C) ((C.k-C.v)*(excess C)^2/(4+(C.k-C.v)*excess C)) with he|he
  · rw [he]
    exact (mul_lt_mul_of_pos_right (ratioD_upper C) h).trans
      (mul_lt_mul_of_pos_left (true_high C).2 hp)
  rw [he]
  apply (mul_lt_mul_of_pos_left (true_tilt C) (ratioD_pos C)).trans
  rw [mul_left_comm, mul_comm (highH C)]
  exact mul_lt_mul_of_pos_right (split C) h'

theorem cost : (C.F false).eval C.v * (grow C C.c C.x * ratioD C * fall C C.j C.x) *
    (C.H true).eval C.x <
    grow C C.c C.x * travel C * ((C.F false).eval C.v * capacity C * highH C) := by
  have hc := growing C (cv C) (vx C)
  have hj : fall C C.j C.x < 1 := sub_lt_self _ (mul_pos (travel_pos C) (right_pos (vj C)))
  have h₁ := mul_lt_of_lt_one_right (mul_pos hc (ratioD_pos C)) hj
  have h₂ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h₁ (Fv_pos C)) (true_high C).1
  apply h₂.trans
  linarith only [mul_lt_mul_of_pos_left (paid_cross C) (mul_pos (Fv_pos C) hc)]

/-- The opposite zero has disappeared from the final bound. -/
theorem opposite :
    retained C * lowF C * (-(C.H false).eval C.v) <
      (C.F false).eval C.v * capacity C * highH C := by
  have he := cost C
  rw [← cross_eq] at he
  have hc := growing C (cv C) (vx C)
  have ht := travel_pos C
  have hp := mul_pos hc ht
  rcases le_or_gt (retained C) 0 with h|h
  · have hh := mul_pos (ratioD_pos C) (true_high C).1
    have hu := pos_of_mul_pos_left (hh.trans (paid_cross C)) ((true_high C).1.trans
      (true_high C).2).le
    have hk := pos_of_mul_pos_right hu ht.le
    exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg h (f_low C).le) (Hv C).le)
      (mul_pos (mul_pos (Fv_pos C) hk) ((true_high C).1.trans (true_high C).2))
  apply lt_of_mul_lt_mul_left _ hp.le
  apply lt_trans _ he
  have hl := (mul_lt_mul_of_pos_right (weak_lower C h) (mul_pos ht (f_low C))).trans
    (mul_lt_mul_of_pos_left (true_low C) ((mul_pos hc h).trans (weak_lower C h)))
  linarith only [mul_lt_mul_of_pos_right hl (Hv C)]

open SPR.General Bands

/-- All the true-axis estimates use the same two physical pins. -/
theorem both_opposite {K : Box 9} {b : ℝ[X]} {d : Pattern} (R : Realization K b d)
    (h : Relocate.direct d ∨ Relocate.reciprocal d) :
    ∃ B : Layout, Conditions B ∧ 0 < unspent B ∧
      demand B * load B < pressure B * ((commonCap B)^2 * toEnd B B.y) ∧
      retained B * lowF B * (-(B.H false).eval B.v) <
        (B.F false).eval B.v * capacity B * highH B := by
  obtain ⟨B,hB,hu,hm⟩ := both_shared R h
  exact ⟨B,hB,hu,hm,opposite B⟩

end
end SPR.N9.SecantPins
