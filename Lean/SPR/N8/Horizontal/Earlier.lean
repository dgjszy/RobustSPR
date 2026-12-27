import SPR.N8.Horizontal.Quadratic

/-!
# The early pair belongs to a disk with a bound on the inverse centre
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

open Twin

namespace Image

variable {B : Pair} {c d m e : ℝ} (h : Image B c d m e)

theorem early_pos {a t : ℝ} (ha : 0 < a) (hm : B.m < a) (ht : a < t) :
    0 < B.val t := by
  have he := B.delta a t
  exact lt_of_le_of_lt (B.nn ha.le)
    (sub_pos.mp (he.trans_gt (mul_pos (sub_pos.mpr ht) (by linarith only [hm,ht]))))

private theorem foot {a t : ℝ} (ha : 0 < a) (hm : B.m < a) (ht : a < t) :
    0 < B.val t - (t - a) * (t - B.m) := by
  have hp := B.nn ha.le
  unfold Pair.val quad at hp ⊢
  linarith only [hp,mul_pos (sub_pos.mpr ht) (sub_pos.mpr hm)]

include h in
theorem earlier {a : ℝ} (ha : 0 < a) (hm : B.m < a) (hc : a < c) (hd : c < d) :
    chi c d a ≤ m ∧ m ≤ 1 ∧ e ≤ 1 ∧ m * chi c d a ≤ e ^ 2 := by
  have he := hc.trans hd
  have h₁ := sub_pos.mpr he
  have h₂ := sub_pos.mpr hd
  rw [chi_first hc hd]
  refine ⟨?_,?_,?_,?_⟩
  · rw [div_le_iff₀ h₁]
    apply le_of_mul_le_mul_right _ h.dp
    have ht := mul_nonneg h₂.le (foot ha hm he).le
    rw [mul_right_comm m,h.mx]
    unfold Pair.val quad mixed at *
    linarith only [ht]
  · apply le_of_mul_le_mul_right _ h.dp
    linarith only [h.middle,mul_nonpos_of_nonneg_of_nonpos h₂.le
      (sub_nonpos.mpr (hm.trans he).le)]
  · apply le_of_sq_le_sq _ zero_le_one
    apply le_of_mul_le_mul_right _ h.dp
    rw [h.sq,one_pow,one_mul,← sub_nonneg,B.delta]
    exact mul_nonneg h₂.le (by linarith only [hc,hd,hm])
  · rw [← mul_div_assoc,div_le_iff₀ h₁]
    apply le_of_mul_le_mul_right _ h.dp
    rw [mul_right_comm m,h.mx,mul_right_comm (e^2),h.sq]
    have ht := mul_nonneg h₂.le (foot ha hm hc).le
    unfold Pair.val quad mixed at *
    linarith only [ht]

end Image

end
end SPR.N8.Horizontal
