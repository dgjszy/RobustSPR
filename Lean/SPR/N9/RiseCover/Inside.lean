import SPR.N9.RiseCover.State

/-!
# Bounds inherited by a real cell containing the three parameters

The true reciprocal lies strictly below the upper face. This also
keeps the quadratic weight denominator positive at that face.
-/

noncomputable section
namespace SPR.N9.RiseCover

abbrev Inside (s : State) (b : Cell ℝ) := Holds b s.p s.d s.x

namespace Inside
variable {s : State} {b : Cell ℝ} (h : Inside s b)
include h

theorem lp_pos : 0 < b.p := lt_of_lt_of_le (by norm_num) h.lp
theorem up_pos : 0 < b.P := s.pp.trans h.hi
theorem up_lt : b.P < 1 := h.up.trans_lt (by norm_num)
theorem x_pos : 0 < b.X := s.xp.trans h.xM

theorem y_pos : 0 < b.Y :=
  sub_pos.mpr ((mul_le_of_le_one_right h.up_pos.le h.ux).trans_lt h.up_lt)

theorem y_low : b.Y < 1 - s.p * s.x :=
  sub_lt_sub_left (mul_lt_mul h.hi h.xM.le s.xp h.up_pos.le) 1

theorem y_lt : b.Y < 1 := sub_lt_self _ (mul_pos h.up_pos h.x_pos)

theorem p_order : b.p < b.P := h.lo.trans_lt h.hi
theorem d_order : b.d < b.D := h.dm.trans_lt h.dM
theorem x_order : b.u < b.X := h.xm.trans_lt h.xM

theorem small : b.d < b.P := h.dm.trans_lt (s.ds.trans h.hi)

theorem delta : max 0 (b.p - b.D) ≤ s.p - s.d :=
  max_le (sub_nonneg.mpr s.ds.le) (sub_le_sub h.lo h.dM.le)

theorem slack_le : s.t ≤ b.slack := by
  apply s.slack.trans
  apply sub_le_sub_left
  rw [div_le_div_iff₀ (mul_pos (by norm_num) h.lp_pos) (mul_pos (by norm_num) s.pp)]
  have hm := sub_nonneg.mpr (h.lo)
  rcases max_choice 0 (b.p - b.D) with hz|hz
  · rw [hz,zero_mul,zero_mul]
    exact (mul_pos (mul_pos (sub_pos.mpr s.ds) (add_pos one_pos s.pp))
      (mul_pos (by norm_num) h.lp_pos)).le
  rw [hz]
  linarith only [mul_nonneg hm (mul_pos h.lp_pos s.pp).le,
    mul_nonneg (sub_nonneg.mpr h.dM.le) (mul_pos (add_pos one_pos h.lp_pos) s.pp).le,
    mul_nonneg hm s.dp.le]

end Inside
end SPR.N9.RiseCover
end
