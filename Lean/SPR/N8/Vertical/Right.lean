import SPR.N8.Vertical.Transfer

/-!
# A strict right-window bound retaining the ratio τ
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Horizontal (Frame quadAt product_less)
open Projection

namespace Full

variable (F : Full)

open Horizontal.Scale (cut_pos)

def minimum (μ : ℝ) := (1-F.s*μ)^3*(1+F.k*μ)*(1+F.a*F.k)

def rebate₀ (μ : ℝ) := 1-F.τ*(F.s*μ)

theorem cash {μ : ℝ} (hm : 0 ≤ μ) (ht : μ ≤ 1) : 0 < F.rebate₀ μ := by
  unfold rebate₀
  exact sub_pos.mpr ((mul_le_of_le_one_left (mul_nonneg F.sp.le hm) F.tt.le).trans_lt
    ((mul_le_of_le_one_right F.sp.le ht).trans_lt F.st))

set_option maxHeartbeats 900000 in
-- Factor matching between the two homogeneous products in the last window.
theorem lower {μ : ℝ} (hm : 0 ≤ μ) (ht : μ < 1) :
    (1 - μ) * (1 - F.r) * F.minimum μ <
      (1 - F.f * μ) ^ 2 * (1 - F.h * μ) ^ 2 * F.rebate₀ μ := by
  have he := F.saved hm ht.le
  have hx := cut_pos F.sp F.st ht.le
  have ho := (mul_lt_of_lt_one_right F.sp F.ot).trans F.st
  have hi := cut_pos (mul_pos F.sp F.IP) ((mul_lt_of_lt_one_right F.sp F.it).trans F.st) ht.le
  have hp := sub_pos.mpr ((mul_lt_of_lt_one_right F.sp F.Pt).trans F.st)
  have hq := cut_pos (mul_pos F.sp F.OP) ho ht.le
  have ha : 0 < F.factor μ*(1-F.s*F.O*μ)^4 := by unfold factor; positivity
  have hh := mul_lt_mul_of_pos_right (F.last μ hm ht) (sq_pos_of_pos hx)
  have hb := mul_le_mul_of_nonneg_left he (show 0 ≤ (1-F.f*μ)^2*(1-F.h*μ)^2 by positivity)
  apply lt_of_mul_lt_mul_right _ ha.le
  refine lt_of_lt_of_le ?_ (hb.trans (le_of_eq ?_))
  · simp only [weak,actual,Frame.square,mul_neg,mul_one,← sub_eq_add_neg,
      sub_neg_eq_add] at hh
    unfold factor minimum
    simp only [pow_succ,pow_zero,one_mul] at hh ⊢
    apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr F.st.le)
    convert hh using 1 <;> simp only [mul_assoc,mul_comm,mul_left_comm]
  · unfold rebate₀
    ac_rfl

end Full

end
end SPR.N8.Vertical
