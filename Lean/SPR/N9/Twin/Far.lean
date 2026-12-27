import SPR.N9.Twin.Order

/-!
# Finite tail bounds for the unpaired logarithms
-/
namespace SPR.N9.Twin
noncomputable section

namespace Segment
variable (P : Segment) {r : ℝ}

theorem span : P.y - P.x ≤ P.length := by
  have hu := sub_pos.mpr P.x1
  have hv := sub_pos.mpr P.y1
  rw [P.len,le_div_iff₀ (mul_pos hu hv)]
  exact mul_le_of_le_one_right (sub_pos.mpr P.xy).le
    ((mul_le_of_le_one_right hu.le (sub_le_self _ P.yp.le)).trans (sub_le_self _ P.xp.le))

theorem left_tail (hr : r < 0) :
    0 < P.val r ∧ P.val r ≤ 1 / (-r) := by
  have h := sub_pos.mpr (hr.trans P.xp)
  have g := sub_pos.mpr (hr.trans P.yp)
  rw [val]
  refine ⟨div_pos (sub_pos.mpr (Real.log_lt_log h (sub_lt_sub_right P.xy r))) P.pos,?_⟩
  have hl := Real.log_le_sub_one_of_pos (div_pos g h)
  rw [Real.log_div g.ne' h.ne'] at hl
  have he : (P.y - r) / (P.x - r) - 1 = (P.y - P.x) / (P.x - r) := by
    field_simp
    ring
  rw [he] at hl
  rw [div_le_iff₀ P.pos]
  refine hl.trans ?_
  rw [mul_comm _ P.length,← div_eq_mul_one_div]
  exact div_le_div₀ P.pos.le P.span (neg_pos.mpr hr) (by linarith only [P.xp])

theorem right_tail (hr : 1 < r) :
    P.val r < 0 ∧ -P.val r ≤ 1 / (r - 1) := by
  have h := sub_pos.mpr (P.x1.trans hr)
  have g := sub_pos.mpr (P.y1.trans hr)
  rw [val,← neg_sub r P.y,← neg_sub r P.x,Real.log_neg_eq_log,Real.log_neg_eq_log]
  refine ⟨div_neg_of_neg_of_pos (sub_neg.mpr (Real.log_lt_log g
    (sub_lt_sub_left P.xy r))) P.pos,?_⟩
  have hl := Real.log_le_sub_one_of_pos (div_pos h g)
  rw [Real.log_div h.ne' g.ne'] at hl
  have he : (r - P.x) / (r - P.y) - 1 = (P.y - P.x) / (r - P.y) := by
    field_simp
    ring
  rw [he] at hl
  rw [← neg_div,neg_sub,div_le_iff₀ P.pos]
  refine hl.trans ?_
  rw [mul_comm _ P.length,← div_eq_mul_one_div]
  exact div_le_div₀ P.pos.le P.span (sub_pos.mpr hr) (sub_le_sub_left P.y1.le _)
end Segment

end
end SPR.N9.Twin
