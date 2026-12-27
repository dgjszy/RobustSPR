import SPR.N9.RiseCover.Cost
import SPR.N9.RiseCover.Quadratic

/-!
# The charge forces every test in the selected cell to fail

The slope is first decreased at the actual pole, with both displaced
factors fixed. Only then do the factors and the pole move.
-/

noncomputable section
namespace SPR.N9.RiseCover.Inside
variable {s : State} {b : Cell ℝ} (h : Inside s b) (q : Charge s)
include h

theorem billed :
    b.fee * (1 - b.P * q.u) ^ 2 <
      s.e * (s.c * pair (q.m / (1 - q.m * q.u)) q.A q.B) := by
  have ht : 0 ≤ 1 + (1 - s.k) * s.x * (1 - s.p + 2 * s.d) / 2 := by
    have := sub_nonneg.mpr s.ku
    have := s.xp
    have := sub_pos.mpr s.pi
    have := s.dp
    positivity
  have hl := sub_le_sub_left (mul_le_mul_of_nonneg_right h.hi.le q.up.le) 1
  exact (mul_le_mul h.fee_le (pow_le_pow_left₀ (h.posU q).le hl 2)
    (sq_nonneg _) ht).trans_lt q.bill

theorem lifted_bill :
    b.fee * (1 - b.P * q.u) ^ 2 <
      b.E * (b.C * pair b.slope (b.high q.u) (b.X - q.u)) := by
  have hi : cap b.d b.rate s.e ≤ 1 := min_le_left _ _
  have hp := pair_le q.ap.le q.bp.le (h.high_le q)
    (q.bl.trans (sub_le_sub h.xM.le le_rfl)) (h.high_unit q) (h.Bunit q)
    (h.actual_rate q) hi
  have hh := pair_pos (h.high_pos q) (h.Bpos q).le (h.high_unit q) hi
  have hm := pair_mono (h.high_pos q).le (h.Bpos q).le (h.high_unit q) (h.Bunit q)
    s.ep.le s.ei.le h.e_cap h.unit_rate (d := b.d)
  rw [Cell.cap_eq] at hm
  apply (h.billed q).trans_le
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hp s.cp.le) s.ep.le)
  rw [mul_left_comm s.e,mul_left_comm b.E]
  exact (mul_le_mul_of_nonneg_right h.c_cap (mul_pos s.ep hh).le).trans
    (mul_le_mul_of_nonneg_left hm h.Cp.le)

theorem above_fee (q : Charge s) : b.fee < b.E * b.ceiling := by
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (1 - b.P * q.u))
  rw [mul_assoc b.E]
  exact (h.lifted_bill q).trans_le (mul_le_mul_of_nonneg_left (h.quad_le q) h.Ep.le)

include q in
theorem impossible (hr : Result b) : False := by
  have h₁ : b.p + b.R < 1 := (add_le_add h.lo h.root_cap).trans_lt s.total
  have h₂ : b.p * (1 + b.d) < b.E * b.C :=
    ((mul_le_mul h.lo (add_le_add_right h.dm 1)
      (add_nonneg zero_le_one h.nd) s.pp.le).trans_lt s.cost).trans_le
        (mul_le_mul h.e_cap h.c_cap s.cp.le h.Ep.le)
  rcases hr with hi|hi|hi|hi|hi|hi|hi
  · exact h.p_order.not_ge hi
  · exact h.d_order.not_ge hi
  · exact h.x_order.not_ge hi
  · exact h₁.not_ge hi
  · exact h₂.not_ge hi
  · exact (h.apos q).not_ge hi
  exact (h.above_fee q).not_ge hi

end SPR.N9.RiseCover.Inside
end
