import SPR.N8.Comparison.Real

/-!
# A linear lower bound for the two terms on the right
-/

namespace SPR.N8.Comparison

noncomputable section

open Gram Panels Envelope

namespace Regular

variable {a : Shape} (h : Regular a) (v : a.Feasible)
include h v

theorem balance : a.R - a.S = a.C - a.W := by
  have he : a.ν * a.E = 1 - a.W + a.C := div_mul_cancel₀ _ h.ep.ne'
  unfold Shape.R Shape.S
  rw [← sub_div, div_eq_iff (add_pos h.lp v.1).ne']
  linarith only [congrArg (fun x => (a.L + a.g) * x) he]

/-- Even before simplifying the second term, the last term alone forces
a lower bound on S. This permits a direct test for large z. -/
theorem lower : a.W + a.C / a.D * a.g < a.S := by
  have hl : a.last < a.lhs := by
    linarith only [h.strict v, h.rhs v, Real.sqrt_nonneg (a.rhs * a.last)]
  have hx : a.C / a.D * a.L < a.R * a.L / (a.D + a.g) := by
    have hb : a.C / a.D * a.L ≤ a.last :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right v.1.le) (div_pos h.cp h.dp).le
    refine lt_of_lt_of_le (hb.trans_lt hl) ?_
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (mul_pos v.2.2.1 h.lp).le
      (sub_le_self _ (div_pos v.1 h.up).le)) (add_pos h.dp v.1).le
  rw [lt_div_iff₀ (add_pos h.dp v.1), mul_right_comm] at hx
  have hh := lt_of_mul_lt_mul_right hx h.lp.le
  rw [mul_add, div_mul_cancel₀ _ h.dp.ne'] at hh
  linarith only [hh, h.balance v]

def cheap (a : Shape) := a.W * a.g * (1 + a.L / a.U) / (a.L - a.D)

theorem cross : a.C / a.D * a.g ≤ Real.sqrt (a.rhs * a.last) := by
  have hc := div_pos h.cp h.dp
  have hl := sub_pos.mpr h.dl
  have hp := mul_pos hc v.1
  have hs : a.C / a.D * a.g ≤ a.S := by linarith only [h.lower v, h.wp]
  have hr : a.C / a.D * a.g * a.g / (a.L - a.D) ≤ a.rhs := by
    apply div_le_div_of_nonneg_right _ hl.le
    exact (mul_le_mul_of_nonneg_right hs v.1.le).trans
      (le_mul_of_one_le_right (mul_pos v.2.2.2.1 v.1).le
        (le_add_of_nonneg_right (div_pos h.lp h.up).le))
  have hk : a.C / a.D * (a.L - a.D) ≤ a.last := by
    apply mul_le_mul_of_nonneg_left _ hc.le
    linarith only [h.dp, v.1]
  apply Real.le_sqrt_of_sq_le
  have he := mul_le_mul hr hk (mul_pos hc hl).le (h.rhs v).le
  refine le_trans (le_of_eq ?_) he
  rw [mul_comm (a.C / a.D) (a.L - a.D), ← mul_assoc, div_mul_cancel₀ _ hl.ne']
  ring

theorem linear : cheap a + a.C / a.D * (a.L + 3 * a.g) < a.lhs := by
  have hs : a.W < a.S := by
    linarith only [h.lower v, mul_pos (div_pos h.cp h.dp) v.1]
  have hr : cheap a ≤ a.rhs :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hs.le v.1.le) (add_pos one_pos (div_pos h.lp h.up)).le)
      (sub_pos.mpr h.dl).le
  have he := h.strict v
  unfold Shape.last at he
  have hx := h.cross v
  unfold Shape.last at hx
  linarith only [he, hx, hr]

end Regular

end
end SPR.N8.Comparison
