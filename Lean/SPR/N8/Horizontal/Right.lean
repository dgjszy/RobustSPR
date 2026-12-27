import SPR.N8.Horizontal.RightLoss

/-!
# Optimizing the right contact with a moving parameter
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

namespace Scale

variable (F : Scale)

def minimum (μ : ℝ) := (1-F.J)*(1-F.J*μ)*(1+F.k*μ)*(1+F.a*F.k)

theorem lower {μ : ℝ} (hm : 0 ≤ μ) (ht : μ < 1) :
    (1 - μ) * (1 - F.r) * F.minimum μ < (1 - F.f * μ) ^ 2 * (1 - F.h * μ) ^ 2 := by
  have he := F.saved hm ht.le
  have hj := sub_pos.mpr F.jt
  have hk := cut_pos F.jp F.jt ht.le
  have ha := cut_pos (mul_pos F.sp F.AP) ((mul_lt_of_lt_one_right F.sp F.At).trans F.st) ht.le
  have hb := cut_pos (mul_pos F.sp F.bp) ((mul_lt_of_lt_one_right F.sp F.Bt).trans F.st) ht.le
  have ho := sub_pos.mpr ((mul_lt_of_lt_one_right F.sp F.ot).trans F.st)
  have ha' : 0 < F.factor μ*(1-F.s*F.O*μ)^4 := lt_of_lt_of_le (by positivity) he
  have hh := mul_lt_mul_of_pos_right (F.last μ hm ht) (mul_pos hk hj)
  have hq := mul_le_mul_of_nonneg_left he (show 0 ≤ (1-F.f*μ)^2*(1-F.h*μ)^2 by positivity)
  apply lt_of_mul_lt_mul_right _ ha'.le
  apply lt_of_lt_of_le _ hq
  simp only [Frame.right,Frame.square,mul_neg,mul_one,← sub_eq_add_neg,
    sub_neg_eq_add] at hh
  unfold factor minimum lastRoot
  convert hh using 1 <;> simp only [mul_assoc,mul_comm,mul_left_comm]


end Scale

end
end SPR.N8.Horizontal
